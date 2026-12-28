import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace F25

/-!
# Tensor Categories

When a calculation uses four factors, mathematicians often erase the parentheses. What makes this safe? If reassociation changes the type of an expression, we should at least compare two different sequences of changes that lead to the same destination.

We begin with a model in which every component can be inspected. The objects are types, the arrows are functions, the identity returns its input and composition applies one function after another. We use the product as a tensor operation. This is a laboratory for monoidal structure. Questions about linearity and duals require separate attention before passing to tensor categories.

The opening calculation needs only functions and ordered pairs. In Lean the first and second entries of a pair p are written p.1 and p.2. Function equality can be proved by giving equal outputs at each input. This principle is called function extensionality.

## A choice that survives counting

Imagine two boxes of simple objects. In each box the labels are even and odd. In both boxes an odd object tensored with an odd object gives the even unit. On paper their multiplication tables coincide. In one box you can forget the labels and keep the underlying vector spaces with their ordinary tensor product. In the other, the minus sign on a certain triple makes that impossible. How could we distinguish the boxes without looking inside?

This is a book about the information that a tensor product carries. The two boxes return in Chapters 35 and 36. By then we will have found a second obstruction to forgetting, visible in a multiplication table alone. Later we will send an object past a test object, record what happens when it comes back, and use the results to identify individual simple objects in a Drinfeld center.

## Preparation and conventions

F14, Monoidal Categories, supplies the language of functors and naturality. A9, Lie Algebras, supplies experience with representations, invariant subspaces and duals. Review tensor products of vector spaces, kernels and quotients, group actions and basic complex linear algebra. Chapters 1–5 are a short diagnostic with minimal prerequisites. The course proper begins in Chapter 6. In calculations with several objects one may suppress identity maps and canonical reassociations after checking the order of the factors. A change in that order needs a specified map.

The default field for the semisimple examples is the complex numbers. A field of other characteristic will always be called out when the distinction matters. All vector spaces for which we take traces or dual bases are finite dimensional. We use finite groups in the graded examples unless we explicitly allow finite support over a larger group. A symbol for an object may also denote its class in a multiplication table. Equalities of classes then mean equalities in the indicated ring, and a decomposition of objects means an isomorphism.

## Routes through the course

**The main route.** Test the product and Fibonacci examples in Chapters 1–5. Study how linearity and duals interact in Chapters 6–18. Then put a basis of simple classes into the Grothendieck ring in Chapters 19–31. Ask how much of a category can be recovered from its resulting matrices. Chapters 32–44 examine associators and braidings on graded vector spaces. Chapters 45–57 study module categories and reconstruct central objects from their crossings. Chapters 58–62 derive tensor products of representations from coproducts. Three seminars in Chapters 63–71 explore projections on Fibonacci paths, condensation and projective modules. Chapter 72 collects further reading and a subject index.

**A seminar on examples.** Read Chapters 1–5, learn the definition of a fusion category and work through the rank two calculations. Compare the two boxes using the graded examples. Finish by deriving the simple objects in the center of the category of vector spaces graded by the permutation group on three letters. Check the dimensions before looking at any tensor product tables.

**A seminar on structure.** Begin with duality and the exactness of tensoring. Study free modules and balanced products, then compare two different module categories for the same tensor category. Finish with reconstruction in Chapter 61. Keep a small ledger of which universal property supplies each arrow and which hypothesis lets you test that arrow on a single object.

## Reading a checked argument

Each numbered result comes with its mathematical argument and a Lean declaration. Try each exercise before reading its solution. To follow a declaration, first read the binders in parentheses as the inputs. The part after the last outer colon is the claim, and the lines after the word by give its proof. A pair of angle brackets supplies the required components of a witness. The commands intro and exact introduce an assumption and supply a term of the required type. The commands rw and simp rewrite an expression and simplify it using known equalities. In a calculation by cases, ask which property is being tested by each branch.

The declarations have different scopes. Some prove an identity for arbitrary operations satisfying named laws. Others compute a necessary equation on a basis or rule out a proposed finite example. The surrounding arguments about linear categories also use ordinary mathematics, including universal properties and results from representation theory. A check of a sign on eight triples certifies exactly that calculation. Extending it by linearity, or proving that all the relevant objects admit such a description, requires its own argument. The last chapters give a reading guide and a subject index.

# 1. Reading the pentagon

For types A and B their product consists of pairs with one entry of each type, in that order. For arrows f and g the product arrow acts separately on the two entries. Reassociation sends a left-nested triple to a right-nested triple without permuting its entries. We write α for that arrow in prose and assoc in code.

**Figure 1 · Two reassociations.** Start at the left. The upper and lower roads lead to the same four entries grouped on the right. Juxtaposition denotes the binary product.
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

theorem noPartners (B : Type) :
    ¬ DualPair Empty B ∧ ¬ DualPair Bool B := by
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

**Figure 3 · The Fibonacci graph.** Begin with the unit at the left. A step tensors by X. Count the paths reaching each label in the last column to predict the fourth power of X.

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
    simp only [fuse, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] <;>
      ac_rfl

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

/-!
# 5. Testing a proposed dimension

A way to compress multiplicity data is to assign a single number to each pair. We ask for a dimension that sends the unit to one, turns direct sum into addition and turns fusion into multiplication. These are conditions on a function. They do not require any construction of a category realizing the rule.

Start by asking for values in the natural numbers. This is what one might expect if each label were to stand for an ordinary finite-dimensional vector space and the operations were to have their usual effects on dimension. We will test the proposal before trying to assign a single vector space.
-/

structure Dimension (d : Mult → Nat) : Prop where
  unit : d I = 1
  sum : ∀ p q, d (add p q) = d p + d q
  product : ∀ p q, d (fuse p q) = d p * d q

/-!

**Lemma 5.1 · The dimension equation.** If d satisfies the three requirements, the square of d at X is one plus d at X.

**Proof.** Read the product requirement backwards to write the square as the dimension of the fusion of X with itself. The table in Chapter 3 identifies this pair with the sum of I and X. Apply the sum requirement and replace the dimension of I by one.
-/

theorem dimensionEquation (d : Mult → Nat) (h : Dimension d) :
    d X * d X = 1 + d X := by
  rw [← h.product, (table X).2.2, h.sum, h.unit]

/-!

**Theorem 5.2 · An integral obstruction.** No natural-valued function on the multiplicity pairs satisfies all three dimension requirements.

**Proof.** Put n equal to the proposed value at X. For n zero or one its square cannot be one larger than n, by direct computation. Otherwise n is at least two. Multiplying this bound by n gives a square at least twice n, and twice n exceeds n plus one in this range. All cases contradict the dimension equation. This excludes the specified numerical target. It says nothing against assigning values in a larger number system.
-/

theorem noDimension : ¬ ∃ d, Dimension d := by
  rintro ⟨d,h⟩
  have eq := dimensionEquation d h
  generalize d X = n at eq
  by_cases small : n ≤ 1
  · have options : n = 0 ∨ n = 1 := by omega
    rcases options with h0 | h1
    · rw [h0] at eq
      simp at eq
    · rw [h1] at eq
      simp at eq
  · have lower := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
    omega

/-!

**Exercise 5.3 · The cost of forgetting the unit.** Suppose an assignment respects sums and products but has value zero at I. Determine the assignment everywhere. Then show that the identically zero assignment really does respect these two operations.

**Solution.** Multiply any pair on the left by I. The result is unchanged by the table. Its assigned number must also be zero times the old number, hence zero. Conversely the constant zero assignment sends every direct sum to zero, which equals zero plus zero, and every fusion to zero, which equals zero times zero. Dropping the normalization therefore allows a degenerate assignment.
-/

theorem zeroCase :
    (∀ d : Mult → Nat, d I = 0 →
      (∀ p q, d (add p q) = d p + d q) →
      (∀ p q, d (fuse p q) = d p * d q) → ∀ p, d p = 0) ∧
    (let z := fun _ : Mult => 0
     z I = 0 ∧ (∀ p q, z (add p q) = z p + z q) ∧
       (∀ p q, z (fuse p q) = z p * z q)) := by
  constructor
  · intro d unit _ mul p
    calc
      d p = d (fuse I p) := congrArg d (table p).1.symm
      _ = 0 := by rw [mul, unit, Nat.zero_mul]
  · exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-!
# 6. What a tensor must remember

A tensor product of objects alone would leave a practical question unanswered. If an experiment changes the left input by f and the right input by g, what change should a joint observer record? The answer must agree with running the two changes in sequence, first on one input and then on the other. It should work in either order. This innocuous requirement will force the scalars of our theory to commute.

**Figure 6 · Naturality.** Each vertical arrow applies the same three maps to the entries. The horizontal arrows change the parentheses. Primes mark the three target objects.

## Arrows in two directions

A category C has objects, sets of arrows Hom(U,V), associative composition and an identity at each object. We write gf for g after f. A functor sends objects to objects and arrows to arrows with the indicated new endpoints, preserving composition and identities. A tensor is a functor from the product category C × C to C. On objects write U ⊗ V. On arrows the bifunctor law reads

(f₂ ⊗ g₂)(f₁ ⊗ g₁) = (f₂ f₁) ⊗ (g₂ g₁).

Also id ⊗ id is the identity of the tensor product. In particular, setting g₁ and f₂ to identities or setting f₁ and g₂ to identities decomposes the same arrow into two different orders of independent changes. This is often called interchange. In the product model the right and left components of an output provide two separate tests of this law.

**Proposition 6.1 · The independent changes.** For functions f from A to B and g from C to D, applying f to the first coordinate and g to the second in either order yields the product arrow.

**Proof.** On input (a,c), the first order goes through (f a,c) and the second through (a,g c). Each ends at (f a,g c). The two intermediate pairs generally have different types. Only the full composites are parallel.
-/

theorem linInterchange (f : A → B) (g : C → D) :
    (fun p : A × C => pairMap id g (pairMap f id p)) =
      pairMap f g ∧
    (fun p : A × C => pairMap f id (pairMap id g p)) =
      pairMap f g := by
  exact ⟨rfl, rfl⟩

/-!
Two functors F and G with the same source and target can be compared by a natural transformation. At each object U give an arrow t(U) from F(U) to G(U). For every f from U to V require G(f)t(U) = t(V)F(f). If every component is invertible the comparison is a natural isomorphism. Reversing the components produces another natural transformation, since multiplying the square on both sides by the relevant inverses reverses it.

A monoidal category has a tensor, an object I, and natural isomorphisms

α(U,V,W) from (U ⊗ V) ⊗ W to U ⊗ (V ⊗ W),

λ(U) from I ⊗ U to U, and ρ(U) from U ⊗ I to U.

The pentagon equates α(U,V,W ⊗ Z) α(U ⊗ V,W,Z) with (id ⊗ α(V,W,Z)) α(U,V ⊗ W,Z) (α(U,V,W) ⊗ id). The triangle equates (id ⊗ λ(V)) α(U,I,V) with ρ(U) ⊗ id. These laws concern paths of structural arrows. Naturality also allows arbitrary input arrows to pass through a structural arrow. Try the following square with one function constant. Structural isomorphisms have to respect even that loss of information.

**Exercise 6.2 · Passing through a bracket.** Show that the associator for products is natural in all three variables simultaneously.

**Solution.** Reading the top edge first changes the entries to f a, g b and h c while they remain left associated. Reassociation then leaves the entries untouched. Along the lower path the same three functions act on the already reassociated entries. The output agrees at every input.
-/

theorem linNatAssoc {U V W : Type}
    (f : A → U) (g : B → V) (h : C → W) :
    (fun p : (A × B) × C =>
      assoc (pairMap (pairMap f g) h p)) =
    (fun p => pairMap f (pairMap g h) (assoc p)) := by
  funext p
  rfl

/-!
## Scalars before addition

An endomorphism of I is called a scalar. There are two ways of combining scalars. One is composition. The other is to tensor them, using the isomorphism from I ⊗ I to I to restore the endpoints. Use the common unit map λ(I) = ρ(I), a standard unit identity of monoidal categories. Naturality of λ says that transporting id ⊗ s gives s. Naturality of ρ gives the other unit law. Interchange survives transport, since consecutive inverse unit maps cancel. The following record isolates exactly the assumptions of the remaining argument. We do not even need to assume associativity separately for that argument.
-/

structure LinScalars (S : Type) where
  e : S
  seq : S → S → S
  par : S → S → S
  sl : ∀ x, seq e x = x
  sr : ∀ x, seq x e = x
  pl : ∀ x, par e x = x
  pr : ∀ x, par x e = x
  grid : ∀ a b c d,
    seq (par a b) (par c d) = par (seq a c) (seq b d)

/-!

**Lemma 6.3 · Two products become one.** Suppose two operations have the same two-sided unit and satisfy the displayed interchange law. Then their values agree on every ordered pair.

**Proof.** Put x at the upper left and y at the lower right of a two by two array, filling the other two places with units. Combining the rows first leaves the sequential product of x and y. Combining the columns first leaves the parallel product in the same order. Interchange identifies them.
-/

theorem linProducts {S : Type} (m : LinScalars S) (x y : S) :
    m.seq x y = m.par x y := by
  have h := m.grid x m.e m.e y
  rw [m.pr, m.pl, m.sr, m.sl] at h
  exact h

/-!

**Theorem 6.4 · Eckmann and Hilton's argument.** Under the same assumptions sequential multiplication is commutative.

**Proof.** Use the other diagonal. Place x at the upper right and y at the lower left. Row order still gives x followed in the array by y. Column order gives y followed by x. Convert the parallel result back to a sequential result by the lemma.
-/

theorem linScalarComm {S : Type} (m : LinScalars S) (x y : S) :
    m.seq x y = m.seq y x := by
  have h := m.grid m.e x y m.e
  rw [m.pl, m.pr, m.sl, m.sr] at h
  exact h.trans (linProducts m y x).symm

/-!

**Exercise 6.5 · An impossible unit.** Can the full function monoid on a two-element set serve as the sequential scalar monoid in this argument?

**Solution.** Compose the two distinct constant functions in both orders. The outer function wins, so the results already disagree on the first input. Any parallel operation with the stated laws would force equality. This also explains why the proof cannot be transplanted to the endomorphisms of an arbitrary object. Tensoring such endomorphisms need not return to the same object with a common unit law.
-/

theorem linImpossible :
    ¬ ∃ m : LinScalars (Bool → Bool),
      ∀ f g, m.seq f g = f ∘ g := by
  rintro ⟨m, h⟩
  have bad := linScalarComm m (fun _ => true) (fun _ => false)
  rw [h, h] at bad
  cases congrFun bad false

/-!
# 7. A proof by rotating trees

For five inputs there are fourteen ways to insert binary parentheses. If all we wanted were a list of leaves, a scan from the left would suffice. In a monoidal category two parenthesizations can evaluate to different objects. We need a specific arrow comparing them. Producing one arrow is easy. The issue is whether a colleague using another sequence of moves gets the same arrow.

First forbid unit insertions. Represent a nonempty expression by a binary tree whose leaves hold labels. A forward move turns ((u v) w) into (u (v w)) anywhere in the tree. In a picture this rotates one internal edge. In the category it means applying one associator and as many identity tensors as the surrounding tree requires.
-/

inductive LinTree (U : Type) where
  | leaf : U → LinTree U
  | fork : LinTree U → LinTree U → LinTree U

def linWord : LinTree A → List A
  | .leaf x => [x]
  | .fork u v => linWord u ++ linWord v

def linSize : LinTree A → Nat
  | .leaf _ => 1
  | .fork u v => linSize u + linSize v

def linWeight : LinTree A → Nat
  | .leaf _ => 0
  | .fork u v => linWeight u + linWeight v + linSize u

inductive LinTurn : LinTree A → LinTree A → Prop where
  | root (u v w) :
      LinTurn (.fork (.fork u v) w) (.fork u (.fork v w))
  | left {u t} (v) : LinTurn u t →
      LinTurn (.fork u v) (.fork t v)
  | right (u) {v t} : LinTurn v t →
      LinTurn (.fork u v) (.fork u t)

/-!

**Lemma 7.1 · Conservation of the word.** One forward move preserves the ordered list of leaves and their number.

**Proof.** At the root this is associativity of concatenation and addition. Inside either child the two quantities are unchanged by induction on the construction of the move. Attaching the untouched child takes the same sum and concatenation on each side.
-/

theorem linWordLaw {u v : LinTree A} (h : LinTurn u v) :
    linWord u = linWord v ∧ linSize u = linSize v := by
  induction h with
  | root u v w =>
    simp [linWord, linSize, List.append_assoc, Nat.add_assoc]
  | left v _ ih => simp [linWord, linSize, ih.1, ih.2]
  | right u _ ih => simp [linWord, linSize, ih.1, ih.2]

/-!

**Exercise 7.2 · The choice of potential.** A fork contributes the number of leaves in its left child to a total weight. Compute the exact decrease at a root turn. Explain why simply counting internal vertices would fail.

**Solution.** Ignore contributions inside u, v and w. Before the turn the two new vertices contribute the size of u twice and that of v once. Afterwards each of u and v is counted once. The decrease is the size of u. Two internal vertices have been replaced by two, so their count cannot detect this progress.
-/

theorem linDrop (u v w : LinTree A) :
    linWeight (.fork (.fork u v) w) =
      linWeight (.fork u (.fork v w)) + linSize u := by
  simp only [linWeight, linSize]
  omega

/-!

**Lemma 7.3 · No empty left child.** Every tree in this grammar has positive size.

**Proof.** A leaf contributes one. At a fork the sizes add, and positivity of even the left contribution suffices. The grammar matters here. A nullary unit of size zero would spoil this proof.
-/

theorem linPositive (t : LinTree A) : 0 < linSize t := by
  induction t with
  | leaf x => exact Nat.zero_lt_one
  | fork u v ih _ =>
    simp only [linSize]
    omega

/-!

**Theorem 7.4 · Descent in context.** Every forward move strictly decreases total weight.

**Proof.** For a root turn combine the previous two results. For a turn in the left child, the weight of that child decreases while its size stays fixed. This second fact protects the contribution of the parent. A turn in the right child leaves the entire left child alone. Induction therefore works at any depth.
-/

theorem linDescent {u v : LinTree A} (h : LinTurn u v) :
    linWeight v < linWeight u := by
  induction h with
  | root u v w =>
    rw [linDrop]
    have pos := linPositive u
    omega
  | left v h ih =>
    simp only [linWeight, (linWordLaw h).2]
    omega
  | right u _ ih =>
    simp only [linWeight]
    omega

/-!
A natural number cannot decrease indefinitely. If no turn is possible then the left child of every fork must be a leaf. This is the right comb on the original ordered list. Thus all maximal forward reductions have the same target as trees. We still owe the stronger assertion about arrows.

## Local choices of a first step

Suppose two moves compete. At disjoint subtrees their square commutes by interchange. If a move occurs inside one of u, v or w in the root pattern, it commutes past the root move by naturality of α in that variable. For example, a move inside v gives an arrow f from v to v′. Whichever edge is taken first, the result is u ⊗ (v′ ⊗ w). The equation of arrows is precisely the naturality square with identities on u and w. Tensoring this square with identities preserves it.

There is one remaining overlap. Both the root and its left child are eligible, so the pattern is (((u v) w) z). The two competing first moves extend to the two routes in the pentagon. The pentagon axiom makes the extended arrows equal. These exhaust the possibilities by descending to the first vertex common to both locations. Identical first steps give the same arrow immediately.

Fix a source t. Prove uniqueness of the arrow to the comb by induction on its weight. For two distinct first moves, complete their local diagram as above. Continue from the common endpoint by any forward path to the comb. At each of the two first successors the induction hypothesis identifies the prescribed remaining path with the detour just constructed. The initial arrows followed by these detours agree. At a comb the assertion holds because the only forward path is empty.

Write n(t) for this unique arrow. For any single forward step a from t to s the proof gives n(s)a = n(t). Inverting a yields the corresponding equation for a backward step. Multiplying along any zigzag from t to r cancels all intermediate normalizations and gives the inverse of n(r) after n(t). Even a very long detour with backward moves contributes no extra automorphism.

-/

def LinDecreases (m : Nat) : List Nat → Prop
  | [] => True
  | n :: ns => n < m ∧ LinDecreases n ns

def linLast (m : Nat) : List Nat → Nat
  | [] => m
  | n :: ns => linLast n ns

/-!

**Exercise 7.5 · A bound before evaluating arrows.** A chain starts at a tree t of weight m and performs n forward turns. Bound n using m and the final weight. Model the recorded weights by a list in which each new entry is strictly smaller than the previous one.

**Solution.** Start with the initial weight outside the list. With no recorded turns, initial and final weights coincide. Each additional entry consumes at least one unit of weight, and the tail satisfies the same estimate from its own initial entry. The length of the list plus the last weight is therefore at most m. The bound may overestimate the length, since a single turn can consume many units.
-/

theorem linBudget (ns : List Nat) (m : Nat)
    (h : LinDecreases m ns) : ns.length + linLast m ns ≤ m := by
  induction ns generalizing m with
  | nil => simp [linLast]
  | cons n ns ih =>
    have bound := ih n h.2
    have lt : n < m := h.1
    simp only [List.length_cons, linLast]
    omega

/-!
## The convention for units

The full coherence theorem of Mac Lane also permits formal copies of I to be inserted and removed. It gives a unique structural arrow between expressions with the same ordered variables and arbitrary such unit insertions. See the reading guide for the version with units. The tree argument here proved the associator part only. It did not use a rewrite that removes a leaf.

For later calculations we suppress unitors and parentheses using full coherence. Restore them by identifying the word required as input to each elementary map and rebracketing to expose it. Do not permute letters during this procedure. A map from U ⊗ V to V ⊗ U needs separate data, even when the two objects happen to be equal.
-/

/-!
# 8. Transporting a tensor

The forgetful functor from finite group representations to finite vector spaces retains a tensor product. The functor of fixed vectors generally loses part of it. To tell them apart, first decide which way to draw the comparison arrow.

**Figure 8 · Changing both inputs.** A structural map from F(A) ⊗ F(B) to F(A ⊗ B) is natural in arrows f from A to C and g from B to D. Each horizontal arrow is a comparison.

A lax monoidal functor F from C to D comes with natural arrows

J(U,V) from F(U) ⊗ F(V) to F(U ⊗ V), and j from I of D to F(I of C).

Starting with (F(U) ⊗ F(V)) ⊗ F(W), first use J on U,V and then on U ⊗ V,W. Follow by F of the associator. Alternatively reassociate in D, apply J on V,W inside, then J on U,V ⊗ W. Require equality. Starting with I ⊗ F(U), inserting j then using J and finally F of the left unitor must give the left unitor in D. Require the corresponding right unit equation too. A strong monoidal functor has invertible J and j. A strict one preserves the tensor and unit on the nose and uses identity comparisons.

A transformation t from F to G is monoidal when it respects both comparisons. Thus t(U ⊗ V) J of F must equal J of G after t(U) ⊗ t(V), and t(I) j of F must equal j of G. Naturality alone gives neither equation.

## A lax comparison with a missing vector

Take representations of the group of order two over the complex numbers. Describe a representation by a vector space with a linear involution s. The fixed subspace consists of x satisfying s x = x. Tensoring fixed vectors gives fixed vectors for the diagonal action and defines J by bilinearity. Both routes of the comparison axiom send a triple of fixed vectors to the same reassociated tensor. Such triples span, so the routes agree. The trivial unit line is already fixed. For a sign line the involution is negation. Its fixed subspace vanishes, yet its tensor square is a trivial line.

The next two calculations capture the arithmetic of that example over the integers. On a chosen generator the action of the sign line has coefficient minus one. Tensor coefficients multiply.
-/

def linSign (z : Int) := -z

/-!

**Lemma 8.1 · Detecting the missing source.** The only integer fixed by negation is zero, while every integer is fixed by multiplication by the product of two negative signs.

**Proof.** A fixed integer satisfies twice that integer equal to zero, forcing it to vanish. The reverse implication is immediate. The two signs on the tensor square multiply to one.
-/

theorem linSignTest (n : Int) :
    (linSign n = n ↔ n = 0) ∧ (-1 : Int) * (-1) * n = n := by
  constructor
  · unfold linSign
    omega
  · simp

/-!

**Exercise 8.2 · No surjection.** Can the coefficient one of the fixed tensor line be obtained as a product of two fixed sign coefficients? Explain why allowing sums of elementary fixed tensors does not repair the vector space example.

**Solution.** The first factor alone must be zero, so the product cannot be one. In the vector space example either fixed line is zero, and every sum of the resulting zero tensors vanishes. A change of basis cannot make J surjective.
-/

theorem linSignGap :
    ¬ ∃ a b : Int, linSign a = a ∧ linSign b = b ∧ a*b = 1 := by
  rintro ⟨a, b, ha, _, prod⟩
  rw [(linSignTest a).1.mp ha, Int.zero_mul] at prod
  contradiction

/-!
## A strong comparison and all tensor powers

For a discrete monoidal category the only morphisms are identities. Objects form a monoid and any strong comparison forces equality of the two object expressions. Replacing a generator by a word in another alphabet gives a useful strict example. Replace each letter in a list and concatenate in order. This is also the object calculation behind evaluating words in a strict monoidal category.
-/

def linSubst (r : A → List B) : List A → List B
  | [] => []
  | a :: as => r a ++ linSubst r as

/-!

**Proposition 8.3 · Concatenating substitutions.** For every replacement rule r, substitution carries the empty word to the empty word and distributes over concatenation.

**Proof.** The empty word gives the unit equation by definition. For the binary equation induct on the first word. With no letters the equation reduces to the left unit law. Otherwise extract the replacement of the leading letter, use the assertion for the tail, and reassociate concatenation.
-/

theorem linSubstLaw (r : A → List B) (xs ys : List A) :
    linSubst r [] = [] ∧
    linSubst r (xs ++ ys) = linSubst r xs ++ linSubst r ys := by
  refine ⟨rfl, ?_⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, linSubst, ih, List.append_assoc]

/-!

**Theorem 8.4 · A free source.** An operation on words that preserves concatenation and the empty word and agrees with r on singleton words equals substitution by r.

**Proof.** Remove the leading singleton as a whole word. Preservation separates its image from that of the shorter word. The singleton rule identifies the first part, and the induction hypothesis identifies the rest. Function extensionality gives equality on the entire free monoid. In particular specifying a functor on every power independently would give many redundant choices.
-/

theorem linFree (r : A → List B) (F : List A → List B)
    (unit : F [] = [])
    (mul : ∀ x y, F (x ++ y) = F x ++ F y)
    (letters : ∀ a, F [a] = r a) :
    F = linSubst r := by
  funext xs
  induction xs with
  | nil => exact unit
  | cons x xs ih =>
    change F ([x] ++ xs) = r x ++ linSubst r xs
    rw [mul, letters, ih]

/-!

**Exercise 8.5 · Two stages of replacement.** First substitute r and then s. Find a single replacement rule giving their composite on every input.

**Solution.** On a letter a use the word obtained by applying the second substitution to r a. The empty input remains empty. At a leading letter distribute the second substitution over the first concatenation and apply induction to the tail. This is the strict word version of composing comparison maps.
-/

theorem linSubstComp (r : A → List B) (s : B → List C)
    (xs : List A) :
    linSubst s (linSubst r xs) = linSubst (linSubst s ∘ r) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [linSubst, (linSubstLaw s _ _).2,
      Function.comp_apply, ih]

/-!
For general strong functors F followed by G the composite comparison first uses the one for G at F(U), F(V) and then applies G to the comparison for F. To verify the three-input equation, slide the inner F comparison past the outer G comparison by naturality. The two G routes now agree by their associativity law. The remaining two F routes agree inside G by the other associativity law. For each unit equation the same procedure slides the F unit map through one G comparison and applies the two unit equations in succession.
-/

/-!
# 9. What linearity adds

From now on fix a field k, usually algebraically closed. Unless explicitly changed, vector spaces are finite dimensional. In a k-linear category each Hom is a k-vector space and composition is bilinear. Thus there is a zero arrow between every ordered pair of objects. An object with zero identity is a zero object, since composing with this identity shows that every arrow to or from the object is zero.

An additive category has a zero object and binary biproducts in addition to its additive Hom structure. For the biproduct P of U and V there are inclusions i,j and projections p,q, in that order. The matrix of composites of projections after inclusions has identities on the diagonal and zeros off it. In the other order one requires ip + jq = id on P. These equations give both universal properties. For instance a pair of arrows f,g with common source has unique column if + jg into P. Applying p and q gives the requested components, and inserting ip + jq shows uniqueness.

A kernel of an arrow f is an arrow u with fu = 0 through which every other such arrow factors uniquely. Reverse all arrows for a cokernel. An abelian category is additive, has all kernels and cokernels, and every monomorphism is a kernel and every epimorphism a cokernel. A monomorphism cancels on the left in composition. An epimorphism cancels on the right. A short exact sequence consists of an arrow realizing the kernel of the next and that next arrow realizing the cokernel of the first, conventionally flanked by zeros.

## Our finiteness convention

Here a tensor category over k is a k-linear abelian category with finite dimensional Hom spaces, objects of finite length, a simple tensor unit with endomorphism field k, and a rigid monoidal structure with tensor k-linear in each argument. Simple means nonzero with no proper nonzero subobject. Finite length means admitting a finite filtration with simple successive quotients. Rigidity, studied below, requires duals on both sides. It implies exactness in each tensor variable. The term finite tensor category further requires finitely many isomorphism classes of simples and enough projectives. In other words, every object must be the target of an epimorphism from a projective object, one whose maps lift along epimorphisms. A fusion category is finite and semisimple, with the ground field convention specified where needed.

Linearity in each argument preserves the biproduct equations under U ⊗ −, the functor of tensoring on the left by U. Indeed it preserves zeros and sums, and functoriality takes care of composition and identities. Consequently the multiplicities in Chapter 3 really do distribute in this way whenever a semisimple tensor category realizes the rules.

## Splittings seen by Hom

Apply the functor Hom(T,−) to a candidate splitting. We obtain a calculation with ordinary functions on arrows. The first observation needs only one side of a splitting.

**Lemma 9.1 · Cancellation from a retraction.** If p after i is the identity, then i takes distinct inputs to distinct outputs.

**Proof.** Apply p to the equality of outputs and cancel each occurrence of p after i. With the input type interpreted as Hom(T,U), this is how a split inclusion becomes a monomorphism.
-/

theorem linRetract (i : A → B) (p : B → A)
    (h : ∀ a, p (i a) = a) (a b : A) (e : i a = i b) :
    a = b := by
  exact (h a).symm.trans ((congrArg p e).trans (h b))

/-!
Here is the full product calculation at a fixed test object. The map make corresponds to forming a column. The reassembly law encodes the identity decomposition.
-/

structure LinColumns (U V P : Type) where
  fst : P → U
  snd : P → V
  make : U → V → P
  first : ∀ u v, fst (make u v) = u
  second : ∀ u v, snd (make u v) = v
  reassemble : ∀ z, make (fst z) (snd z) = z

/-!

**Proposition 9.2 · Testing both projections.** In this record two columns are equal exactly when their two projections agree.

**Proof.** Equality gives both component equalities by applying the projections. Conversely reassemble the first column, replace its components by those of the second, and use reassembly once more.
-/

theorem linColumnEq (d : LinColumns A B C) (x y : C) :
    x = y ↔ d.fst x = d.fst y ∧ d.snd x = d.snd y := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨e, f⟩
    exact (d.reassemble x).symm.trans (by
      rw [e, f, d.reassemble])

/-!

**Exercise 9.3 · Existence with all parameters.** Given two families of coordinates on D, construct the family of columns and prove that any family having those coordinates equals it.

**Solution.** Use make independently at every argument. The first and second laws verify the coordinates. For a second family use the previous test pointwise, then invoke equality of functions. There is no choice of a basis anywhere in the argument.
-/

theorem linAssemble (d : LinColumns A B C)
    (f : D → A) (g : D → B) :
    ∃ t : D → C,
      (∀ x, d.fst (t x) = f x ∧ d.snd (t x) = g x) ∧
      ∀ s : D → C,
        (∀ x, d.fst (s x) = f x ∧ d.snd (s x) = g x) → s = t := by
  refine ⟨fun x => d.make (f x) (g x), ?_, ?_⟩
  · intro x
    exact ⟨d.first _ _, d.second _ _⟩
  · intro s h
    funext x
    apply (linColumnEq d _ _).mpr
    exact ⟨(h x).1.trans (d.first _ _).symm,
      (h x).2.trans (d.second _ _).symm⟩

/-!

**Exercise 9.4 · Why reassembly matters.** Can a point be reconstructed uniquely from its first two Boolean coordinates if a third Boolean coordinate is allowed? Exhibit a choice of make with both projection laws but two different points over the same coordinates.

**Solution.** Set the last coordinate to false when creating a triple. Changing that coordinate to true preserves both projections. Hence the equations on projections after inclusions have to be supplemented by an identity on the ambient object. In a vector space one can hide an entire complementary summand in the same way.
-/

theorem linThird :
    ∃ m : Bool → Bool → Bool × Bool × Bool,
      (∀ x y, (m x y).1 = x ∧ (m x y).2.1 = y) ∧
      ∃ p, m p.1 p.2.1 ≠ (p : Bool × Bool × Bool) := by
  refine ⟨fun x y => (x,y,false), fun _ _ => ⟨rfl,rfl⟩,
    (false,false,true), ?_⟩
  decide

/-!
A functor preserving sums of arrows is called additive. Over a general field this condition is weaker than k-linearity. Even when both properties hold one must prove exactness separately. Tensoring abelian groups with the group of order two, for instance, kills the injectivity of multiplication by two on the integers. What rescues tensoring in rigid categories is the existence of adjoints on both sides, a question we return to in Chapter 13.
-/

/-!
# 10. The universal property of a pure tensor

Take vector spaces U,V. We want to replace a bilinear question with a linear one. A tensor product consists of a space T and a bilinear map b from U × V to T such that, for every W, composition with b gives a bijection from linear maps out of T into W to bilinear maps from U × V into W. Write u ⊗ v for b(u,v). This notation uses the same symbol as the tensor of spaces, but here its arguments are vectors.

## Construction and uniqueness

Start with the free vector space on symbols indexed by pairs (u,v). It is the space of finite formal linear combinations of pairs. Quotient by the subspace spanned by the relations expressing additivity and scalar multiplication in each slot separately. For example the symbol for (u + u′,v) minus the symbols for (u,v) and (u′,v) is set to zero. Put b(u,v) equal to the class of its symbol. The relations give bilinearity. Any bilinear map extends linearly to the free space by summing its values with the given coefficients, and kills each generating relation. It therefore descends to the quotient. Uniqueness follows because the classes of the symbols span.

If a second pair T′, b′ has the same property, b′ factors through a unique map from T to T′. Reverse the roles to get a map back. Each composite fixes every generating class, hence is the identity. This proves a unique isomorphism respecting the distinguished maps. An arbitrary isomorphism of the underlying vector spaces need not respect them.

Separate bilinearity also gives functoriality. Given linear f,g there is a unique linear arrow sending u ⊗ v to f(u) ⊗ g(v). The identity and composition laws hold on these generators and hence everywhere. Applying the universal property twice identifies maps out of either bracketing of three spaces with trilinear maps. For example the first extension in two variables remains linear in the third because both sides of each linearity equation agree on generators. This gives a unique associator matching triples. The pentagon follows by testing quadruples. Multiplication by scalars supplies both unitors, and the triangle follows by testing a scalar between two vectors.

## Four coordinates

For bases indexed by i and j the tensors of pairs of basis vectors span by expansion in each variable. They are independent because the product of the ith and jth coordinate functionals gives a bilinear test extracting exactly one coefficient. In particular the dimension of T is the product of the two input dimensions. This basis argument also shows that the zero space tensored with anything is zero.

To see the universal property at work take two copies of a plane. Record the four coefficients in row order. For the checked computation we work with free modules over the integers. A tile is a two by two array. Multiplication of coefficients remains ordinary integer multiplication.
-/

abbrev LinVec := Int × Int
abbrev LinTile := LinVec × LinVec

def linOuter (x y : LinVec) : LinTile :=
  ((x.1*y.1, x.1*y.2), (x.2*y.1, x.2*y.2))

def linPlus (x y : LinVec) : LinVec := (x.1+y.1, x.2+y.2)

def linSum (a b : LinTile) : LinTile :=
  (linPlus a.1 b.1, linPlus a.2 b.2)

def linE : LinVec := (1,0)
def linF : LinVec := (0,1)

/-!

**Lemma 10.1 · A relation in the quotient.** The outer array carries sums in either slot to the sum of the corresponding arrays.

**Proof.** In the first slot every entry has a sum as its left factor. Expand by right distributivity. In the second slot use left distributivity. No cross terms appear because just one input has changed at a time.
-/

theorem linOuterAdd (u v w : LinVec) :
    linOuter (linPlus u v) w =
      linSum (linOuter u w) (linOuter v w) ∧
    linOuter u (linPlus v w) =
      linSum (linOuter u v) (linOuter u w) := by
  simp [linOuter, linSum, linPlus, Int.add_mul, Int.mul_add]

/-!

**Proposition 10.2 · Two simple summands suffice.** Every tile is the sum of the outer array of the first basis vector with the first row and that of the second basis vector with the second row.

**Proof.** The first summand has the required upper row and a vanishing lower row. The second contributes the lower row and zero above. Adding the rows separately recovers the tile.
-/

theorem linRows (a : LinTile) :
    linSum (linOuter linE a.1) (linOuter linF a.2) = a := by
  simp [linOuter, linSum, linPlus, linE, linF]

/-!

**Theorem 10.3 · Uniqueness of a readout.** Two additive integer-valued functions on tiles agreeing on all outer arrays agree on every tile.

**Proof.** Expand the tile by rows exactly once. Additivity expresses either proposed value as a sum of two values on outer arrays. Equality on these two inputs finishes the comparison. There is no need to classify all decompositions of the tile.
-/

theorem linReadout (f g : LinTile → Int)
    (hf : ∀ a b, f (linSum a b) = f a + f b)
    (hg : ∀ a b, g (linSum a b) = g a + g b)
    (h : ∀ x y, f (linOuter x y) = g (linOuter x y)) :
    f = g := by
  funext a
  rw [← linRows a, hf, hg, h, h]

/-!
We can extend the determinant pairing by reading off two entries.
-/

def linSkew (a : LinTile) := a.1.2 - a.2.1

/-!

**Exercise 10.4 · Extending an alternating form.** Construct an additive readout which on the outer array of x,y gives the determinant of the two input columns.

**Solution.** Read the upper right entry minus the lower left. This is additive because subtraction distributes over paired sums. On a pure input the difference is the first coordinate of x times the second of y minus the second of x times the first of y. The theorem proves uniqueness.
-/

theorem linAlternator :
    (∀ a b, linSkew (linSum a b) = linSkew a + linSkew b) ∧
    ∀ x y, linSkew (linOuter x y) = x.1*y.2 - x.2*y.1 := by
  constructor
  · intro a b
    simp only [linSkew, linSum, linPlus]
    omega
  · exact fun _ _ => rfl

/-!

**Exercise 10.5 · A tensor that cannot be pure.** Show that the identity tile cannot be the outer array of two integer vectors.

**Solution.** In an outer array the products along the two diagonals agree, since both are the product of the same four coordinates. The identity tile has diagonal products one and zero. Thus a tensor can require a sum even though all linear maps from the space are determined by their values on pure tensors.
-/

theorem linMixed : ¬ ∃ x y, linOuter x y = (linE,linF) := by
  rintro ⟨x,y,h⟩
  have cross : (linOuter x y).1.1 * (linOuter x y).2.2 =
      (linOuter x y).1.2 * (linOuter x y).2.1 := by
    simp only [linOuter]
    ac_rfl
  rw [h] at cross
  contradiction

/-!
# 11. Reading a tensor of matrices

A common error in numerical work is to treat an array with two labels as a single ordered list before specifying which label varies faster. Suppose U and V each have two ordered basis vectors. We order pairs by taking the U label first, so the V label changes fastest. A pure input has four coefficients, arranged as in Chapter 10. A tensor of endomorphisms has sixteen entries indexed by an output pair and an input pair.

If f has matrix M and g has matrix N, the coefficient of eᵢ ⊗ eⱼ in f(eₐ) ⊗ g(eᵦ) is the product M(i,a) N(j,b). This is the Kronecker product. Outer arrays in the previous chapter represented vectors. Here both M and N stand for arrows. Their tensor acts on the space of arrays. Changing from one order of pairs to another conjugates the matrix of the operator by the permutation matrix changing the order.

Our two labels are false and true. The function linAt converts a tile to a table indexed by labels. For composition the inner label ranges over both possibilities.
-/

abbrev LinMat := Bool → Bool → Int

def linAt (t : LinTile) : LinMat
  | false, false => t.1.1
  | false, true => t.1.2
  | true, false => t.2.1
  | true, true => t.2.2

def linMul (m n : LinMat) : LinMat :=
  fun i k => m i false * n false k + m i true * n true k

def linKron (m n : LinMat) (i j a b : Bool) :=
  m i a * n j b

def linDelta (i j : Bool) : Int := if i = j then 1 else 0

/-!

**Exercise 11.1 · Where does the identity sit?** Compute the tensor of the identity matrix with itself. Describe its support as a condition on ordered pairs.

**Solution.** A product of two Kronecker deltas is one exactly when both tests succeed. This means equality of the output pair with the input pair. If either test fails the product vanishes.
-/

theorem linKronId (i j a b : Bool) :
    linKron linDelta linDelta i j a b =
      if (i,j) = (a,b) then 1 else 0 := by
  cases i <;> cases j <;> cases a <;> cases b <;> decide

/-!
Consider two consecutive tensors of matrices. Let p and q act first, followed by m and n. The intermediate row and column labels each have two possible values. Below we write out the four contributions to the resulting entry. This is a small case of changing the order of a finite sum.
-/

def linThrough (m n p q : LinMat) (i j a b : Bool) :=
  let t := fun r s =>
    linKron m n i j r s * linKron p q r s a b
  t false false + t false true + t true false + t true true

/-!

**Theorem 11.2 · Interchange in coordinates.** Composing the two four by four operators gives the Kronecker product of the two separate composites.

**Proof.** Expand the product on the right. Select an intermediate label r for the first composite and s for the second. Its term contains m(i,r), p(r,a), n(j,s) and q(s,b). Exchange the middle two factors and group by time of application. This is the term indexed by (r,s) on the left. Reassociating the four-term sum establishes equality. The exchange of coefficients uses commutativity of the scalar ring.
-/

theorem linKronMul (m n p q : LinMat) (i j a b : Bool) :
    linThrough m n p q i j a b =
      linKron (linMul m p) (linMul n q) i j a b := by
  simp only [linThrough, linKron, linMul, Int.add_mul, Int.mul_add]
  ac_rfl

/-!
## One array, two descriptions

Write the input vector as an array T(a,b). The output at (i,j) is the sum of M(i,a) N(j,b) T(a,b) over a and b. Looking at T as a rectangular matrix, this is the (i,j) entry of M T N transposed on the last factor only, that is, M T (Nᵀ). The transpose occurs because b is the column index of T and we must sum over it. No inverse is involved here.
-/

def linTrn (m : LinMat) : LinMat := fun i j => m j i

def linAct (m n t : LinMat) (i j : Bool) :=
  let c := fun a b => linKron m n i j a b * t a b
  c false false + c false true + c true false + c true true

/-!

**Proposition 11.3 · Multiplying an array on both sides.** Acting on a two by two array by the tensor of m and n gives the same entries as multiplying by m on the left and the transpose of n on the right.

**Proof.** The first matrix product contracts a. The second contracts b and contributes the entry of n with row j and column b. Distribute these sums and group each term by its pair of contracted indices. All four coefficients agree.
-/

theorem linArrayLaw (m n t : LinMat) :
    linAct m n t = linMul (linMul m t) (linTrn n) := by
  funext i j
  simp only [linAct, linKron, linMul, linTrn, Int.add_mul]
  ac_rfl

/-!

**Exercise 11.4 · A mistaken convention.** Take m and the input array to be identities. Let n have only an upper right entry, equal to one. Compute the two off-diagonal output coefficients. What error results from omitting the transpose?

**Solution.** The output is the transpose of n. Its lower left entry is one and its upper right entry is zero. Multiplication by n on the right without transposition would place the one in the upper right. Symmetric test matrices conceal this error.
-/

theorem linOffDiagonal :
    let n := linAt ((0,1),(0,0))
    let o := linAct linDelta n linDelta
    o true false = 1 ∧ o false true = 0 ∧
      linMul linDelta n false true = 1 := by
  decide

/-!

**Proposition 11.5 · Reversing a composite.** The transpose of the composite mn equals the composite of the transposes in reverse order.

**Proof.** In the entry with output i and input j on the left, sum m(j,r)n(r,i) over r. Commuting the two scalar factors gives n transposed at (i,r) times m transposed at (r,j). This is the right side. The reversal will reappear when duals turn arrows around.
-/

theorem linBackwards (m n : LinMat) :
    linTrn (linMul m n) = linMul (linTrn n) (linTrn m) := by
  funext i j
  simp only [linTrn, linMul]
  ac_rfl

/-!
# 12. Which cup belongs to this cap?

A left dual of U is an object U∨ together with an evaluation ev from U∨ ⊗ U to I and a coevaluation coev from I to U ⊗ U∨. The first snake identity requires

(id on U ⊗ ev)(coev ⊗ id on U) = id on U.

The second requires

(ev ⊗ id on U∨)(id on U∨ ⊗ coev) = id on U∨.

Parentheses and unitors are understood as in Chapter 7. For a right dual reverse the order of the two objects in each of the structural maps, with matching snake identities. In diagrams the evaluation is a cap and the coevaluation a cup. A strand cannot turn through a cap of the wrong orientation.

**Figure 12 · A snake identity.** Read upwards. The cup creates a dual basis sum on the left. The cap evaluates each dual vector on the input from the right. After contraction only the original vector remains.

## Why the vector space cup works

For a vector space U take its linear dual and use evaluation of functionals on vectors. Choose a basis eᵢ with dual basis eᵢ∨. Send one to the sum of eᵢ ⊗ eᵢ∨. The first snake sends x to the sum of eᵢ times its ith coordinate, hence to x. The second sends a functional f to the sum of f(eᵢ)eᵢ∨. This agrees with f on every basis element. Using the same formulas with reversed order gives a right dual.

The sum defining the cup corresponds to the identity under the map from U ⊗ U∨ to End(U) sending x ⊗ f to the operator v ↦ f(v)x. The elementary tensors of basis vectors and dual basis functionals map to the matrix units, so the map is an isomorphism. Its definition involved no basis. Hence the element corresponding to the identity is independent of the chosen basis too.

Try the same construction in the category of all vector spaces. Whatever auxiliary space is proposed as dual, a cup sends one to a finite sum of pure tensors. The first snake then has image in the finite span of the first entries. If it is the identity, U is finite dimensional. This obstruction comes from the algebraic tensor product. The failure of cartesian duals in Chapter 2 had a different origin.

## The matrix of the two contractions

Fix two ordered bases of length two. Put the cap coefficients into E with rows indexed by dual labels and columns by primal labels. Put the cup coefficients into C with primal rows and dual columns. The first snake contracts the dual index and gives CE. The second contracts the primal index. Its coefficient from dual label j to dual label l is the entry of EC in row j and column l. In column convention its matrix is therefore the transpose of EC. It is the identity exactly when EC is the identity. For the following computation both coefficient systems are integer matrices.
-/

def LinSnakes (c e : LinMat) : Prop :=
  linMul c e = linDelta ∧ linMul e c = linDelta

/-!

**Lemma 12.1 · Two-sided identity.** Multiplication on either side of any matrix by the delta matrix leaves it unchanged.

**Proof.** For left multiplication the only surviving inner index is the output index. For right multiplication it is the input index. In each case the matching delta contributes one.
-/

theorem linMatrixUnit (m : LinMat) :
    linMul linDelta m = m ∧ linMul m linDelta = m := by
  constructor <;> funext i j <;>
    cases i <;> cases j <;> simp [linMul, linDelta]

/-!

**Lemma 12.2 · Three contractions.** The matrix product defined in Chapter 11 is associative.

**Proof.** For a fixed output and input, distribute the sum over the two intermediate indices. Both expressions contain one triple product for each ordered pair. Reassociate the triple products and group the four summands in the other order.
-/

theorem linMatrixAssoc (m n p : LinMat) :
    linMul (linMul m n) p = linMul m (linMul n p) := by
  funext i j
  simp only [linMul, Int.add_mul, Int.mul_add, Int.mul_assoc]
  ac_rfl

/-!

**Proposition 12.3 · The cup is forced.** For a fixed cap e, a cup c satisfying the first snake and a cup d satisfying the second snake coincide.

**Proof.** Insert the identity ed on the right of c. Reassociate and replace ce by the identity on the left of d. Removing this identity gives d. In the categorical version the same operation is performed with nested cups and a cap, using one snake in each direction.
-/

theorem linCupUnique (c d e : LinMat)
    (hc : linMul c e = linDelta)
    (hd : linMul e d = linDelta) : c = d := by
  calc
    c = linMul c linDelta := (linMatrixUnit c).2.symm
    _ = linMul c (linMul e d) := by rw [hd]
    _ = linMul (linMul c e) d := (linMatrixAssoc c e d).symm
    _ = d := by rw [hc, (linMatrixUnit d).1]

/-!

**Exercise 12.4 · A shear of the dual basis.** Suppose the cap matrix has diagonal entries one, upper right entry t and lower left entry zero. Choose the cup and verify both snakes for every integer t.

**Solution.** Subtract t in the upper right entry of the identity to form the inverse shear. In either product the diagonal is unchanged and the upper right entry is t plus its negative. Thus a tilted pairing needs a correspondingly adjusted cup. Keeping both upper right entries equal would double the shear.
-/

theorem linShear (t : Int) :
    LinSnakes (linAt ((1,-t),(0,1))) (linAt ((1,t),(0,1))) := by
  constructor <;> funext i j <;>
    cases i <;> cases j <;> simp [linMul, linAt, linDelta] <;> omega

/-!

**Exercise 12.5 · A lost coordinate.** Suppose the cap has a zero second column. Prove that no cup can satisfy even the first snake.

**Solution.** Inspect the lower right coefficient of CE. Both summands contain entries in the zero column. Hence it is zero, whereas the corresponding identity coefficient is one.
-/

theorem linLost (e : LinMat) (h : ∀ i, e i true = 0) :
    ¬ ∃ c, linMul c e = linDelta := by
  rintro ⟨c,hc⟩
  have diag := congrFun (congrFun hc true) true
  simp [linMul, h, linDelta] at diag

/-!
A useful warning comes from the one by one case over the integers. The cap coefficient two has zero kernel but admits no integral cup, since twice an integer cannot be one. Over a field a square matrix with zero kernel is invertible. Over a general ring checking the snake equations directly avoids this hidden change of assumptions.
-/

/-!
# 13. Moving an input across a Hom

The advantage of a dual is that it lets us solve an equation of types. Given a map f from A ⊗ U to B, we can move U to the target at the cost of replacing it by U∨. The result is an arrow from A to B ⊗ U∨. First create U ⊗ U∨ to the right of A, then apply f to the first two factors. Denote the result by Φ(f). In the reverse direction, given g from A to B ⊗ U∨, apply g to the first factor of A ⊗ U and evaluate the last two factors. Call the result Ψ(g).

Expand ΨΦ(f). The expression first inserts a cup immediately to the left of the final U. Now f and the cap act on disjoint pairs. Interchange allows the cap to act first. The first snake erases the cup and cap and leaves f. Similarly ΦΨ(g) can be rearranged so that g acts first, followed by the second snake on its output U∨. This leaves g. Precomposing at A or postcomposing at B commutes with the construction by interchange. Thus these are inverse bijections natural in A and B.

This is an adjunction. Write L for tensoring on the right by U and R for tensoring on the right by U∨. Then L is left adjoint to R. The adjunction is the family of natural bijections Hom(LA,B) ≅ Hom(A,RB). The identity of LA corresponds to the unit from A to RLA, insertion of a cup. The identity of RB corresponds to the counit from LRB to B, contraction by a cap. The triangle identities for this unit and counit are exactly the two snake cancellations with spectator factors attached.

## What a single square remembers

To check the logical steps we isolate the data between two Hom sets. The type of arrows on each side is arbitrary. In the code go means Φ and back means Ψ.
-/

structure LinMove (P Q : Type) where
  go : P → Q
  back : Q → P
  cancel : ∀ p, back (go p) = p
  restore : ∀ q, go (back q) = q

/-!

**Proposition 13.1 · Transposing an equation.** For a pair of inverse moves, the equation Φ(f) = g holds exactly when f = Ψ(g).

**Proof.** Apply Ψ to the first equation and cancel it against Φ. Conversely apply Φ to the second and use the other cancellation. The two directions require different snake identities.
-/

theorem linTransposeEq (m : LinMove A B) (f : A) (g : B) :
    m.go f = g ↔ f = m.back g := by
  constructor
  · intro h
    exact (m.cancel f).symm.trans (congrArg m.back h)
  · intro h
    exact (congrArg m.go h).trans (m.restore g)

/-!

**Exercise 13.2 · Naturality backwards.** Suppose h and k carry the two sides of a Hom comparison to the sides of another, with kΦ = Φ′h. Prove hΨ = Ψ′k.

**Solution.** Apply the forward square to Ψ(g). On its left the successive moves cancel. The resulting equation has Φ′ on the right. Reverse the equality and transpose using the preceding proposition.
-/

theorem linSquare (m : LinMove A B) (n : LinMove C D)
    (h : A → C) (k : B → D)
    (sq : ∀ f, k (m.go f) = n.go (h f)) (g : B) :
    h (m.back g) = n.back (k g) := by
  apply (linTransposeEq n _ _).mp
  rw [← sq, m.restore]

/-!

**Lemma 13.3 · Transporting a cancellation test.** In the preceding square, if h is injective then k is injective.

**Proof.** Suppose k gives equal outputs. Use the reversed naturality square to get equal outputs under h for the two inverse images. Cancel h. Applying Φ restores the original inputs. When h is postcomposition by a monomorphism, this is the Hom calculation showing that a right adjoint preserves monomorphisms.
-/

theorem linMono (m : LinMove A B) (n : LinMove C D)
    (h : A → C) (k : B → D)
    (sq : ∀ f, k (m.go f) = n.go (h f))
    (inj : ∀ x y, h x = h y → x = y)
    (p q : B) (eq : k p = k q) : p = q := by
  have e : m.back p = m.back q := by
    apply inj
    rw [linSquare m n h k sq, linSquare m n h k sq, eq]
  exact linRetract m.back m.go m.restore p q e

/-!
## The whole kernel

Let u from K to B be a kernel of b from B to C. For every A, postcomposition with u identifies Hom(LA,K) with the arrows in Hom(LA,B) killed by b. Transport these two sets along Φ. By naturality and preservation of zero, this identifies Hom(A,RK) with the arrows from A to RB killed by Rb, via composition with Ru. As A is arbitrary, Ru is a kernel of Rb.

One detail matters. A natural bijection need not respect an arbitrary chosen point of each set. In the present case Φ takes zero to zero because tensoring by an identity is linear on arrows and composing with zero gives zero. The same holds for Ψ. The next exercise isolates the elementwise argument, including this detail.

**Exercise 13.4 · The inverse image of zero.** In the naturality square, assume the second move takes the distinguished zero in C to that in D. For a point p of B prove that k(p) is zero exactly when h(Ψ(p)) is zero.

**Solution.** Express k(p) as Φ′ applied to h(Ψ(p)). This uses the square and the cancellation ΦΨ. Replace the zero of D by the forward image of the zero of C. Cancel the injective forward move for one direction and apply it to equality for the other.
-/

theorem linZeroFiber (m : LinMove A B) (n : LinMove C D)
    (h : A → C) (k : B → D)
    (sq : ∀ f, k (m.go f) = n.go (h f))
    (z : C) (w : D) (hz : n.go z = w) (p : B) :
    k p = w ↔ h (m.back p) = z := by
  have e := sq (m.back p)
  rw [m.restore] at e
  rw [e, ← hz]
  exact ⟨linRetract n.go n.back n.cancel _ _,
    fun h' => congrArg n.go h'⟩

/-!
Reversing arrows shows that an additive left adjoint preserves cokernels. Tensoring on the right by U is also a right adjoint, to tensoring on the right by a right dual of U. Indeed U serves as a left dual of that right dual, using the given maps. Hence this tensor functor preserves kernels and cokernels. The mirror argument works for tensoring on the left. In an abelian category a short exact sequence is characterized by a kernel and a cokernel as in Chapter 9. We have proved exactness in each variable without a semisimplicity assumption.

Do not replace separate exactness by exactness on the product category. Take the split short exact sequence in pairs of vector spaces whose first nonzero term is (k,0), middle term (k,k) and final nonzero term (0,k). Applying tensor to the two entries gives zero, then k, then zero. Exactness fails at the middle.
-/

/-!
# 14. The order of two returning strands

A strand labelled U ⊗ V bends around a cup. In what order do the returning labels appear? Follow the Hom calculation on an arrow from A ⊗ U ⊗ V to B. Move the last factor V to the right of B first. Only then is U adjacent to the end of the remaining input. Its move puts U∨ after V∨. We obtain arrows from A to B ⊗ V∨ ⊗ U∨. No crossing has been used.

The same recipe gives the structure maps for a left dual of U ⊗ V. Start with the cup for U, and insert the cup for V between its outputs. The resulting word is U V V∨ U∨. To evaluate V∨ U∨ U V contract the middle pair first, then the remaining pair. In the first snake, interchange lets the U cap act immediately after the U cup with the original U strand. The U snake leaves the V snake, giving the identity on both. The second snake reduces in the reverse nesting order using the identities on dual strands.

## Combining the moves

The three types below represent arrows at the start, after moving V, and after moving U. Read back from right to left to undo both moves.
-/

def linChain (m : LinMove A B) (n : LinMove B C) : LinMove A C :=
  { go := n.go ∘ m.go
    back := m.back ∘ n.back
    cancel := by
      intro a
      simp only [Function.comp_apply, n.cancel, m.cancel]
    restore := by
      intro c
      simp only [Function.comp_apply, m.restore, n.restore] }

/-!

**Proposition 14.1 · Naturality of a composite move.** Two successive naturality squares give the outer square, with the composite move on each row.

**Proof.** Start with the lower composite applied to the changed input. The first square moves the change through the first comparison. The second square moves it through the remaining comparison. The intermediate change has disappeared from the boundary.
-/

theorem linChainSquare {P Q : Type}
    (m : LinMove A B) (n : LinMove B C)
    (r : LinMove D P) (s : LinMove P Q)
    (f : A → D) (g : B → P) (h : C → Q)
    (one : ∀ a, g (m.go a) = r.go (f a))
    (two : ∀ b, h (n.go b) = s.go (g b)) (a : A) :
    h ((linChain m n).go a) = (linChain r s).go (f a) := by
  change h (n.go (m.go a)) = s.go (r.go (f a))
  rw [two, one]

/-!

**Exercise 14.2 · Two choices of dual.** If m and n compare the same type of inputs with two possibly different types of outputs, construct an invertible comparison between the outputs carrying each m-image to the corresponding n-image. Show that its forward map is forced.

**Solution.** Undo m and then use n. Its inverse undoes n and uses m. Both composites cancel in pairs. Every input to the proposed comparison is the image under m of its own inverse image, so its value is determined by the stated requirement.
-/

theorem linCompare (m : LinMove A B) (n : LinMove A C) :
    ∃ t : LinMove B C,
      (∀ a, t.go (m.go a) = n.go a) ∧
      ∀ u : B → C, (∀ a, u (m.go a) = n.go a) → u = t.go := by
  let rev : LinMove B A := ⟨m.back,m.go,m.restore,m.cancel⟩
  refine ⟨linChain rev n, ?_, ?_⟩
  · intro a
    change n.go (m.back (m.go a)) = n.go a
    rw [m.cancel]
  · intro u h
    funext b
    change u b = n.go (m.back b)
    rw [← h, m.restore]

/-!
Apply this comparison naturally to all test objects A and put B of the opening calculation equal to the unit. Two choices of dual Y and Z give a natural bijection from Hom(A,Y) to Hom(A,Z). Evaluate it at the identity of Y to get t from Y to Z. Naturality under precomposition by any arrow a from A to Y says that the comparison must send a to ta. In the reverse direction the inverse natural bijection gives s. Evaluating the inverse identities on identity maps gives st and ts equal to the respective identities. Thus the representing objects are isomorphic by an arrow uniquely determined by the comparison. This is the elementary form of the Yoneda argument.

## An arrow reflected

For a map f from U to V, define f∨ from V∨ to U∨ as the unique transpose of the cap for V preceded by id ⊗ f. The defining equation is

ev of U after (f∨ ⊗ id) = ev of V after (id ⊗ f).

For identity f the identity solves this equation. For g after f, apply the equation for f and then the one for g, moving the two arrows across the cap one at a time. Uniqueness gives (gf)∨ = f∨g∨. We have a contravariant functor. Combined with the construction at the start of this chapter, it reverses tensor order. The dual of a tensor of arrows is the tensor of their duals in reverse order under the displayed comparisons, since the cap equation applies first to the inner and then the outer cap.

The following symbolic model records only the order of labels, with a supplied operation d on individual labels.
-/

def linMirror (d : A → B) (xs : List A) :=
  (xs.map d).reverse

/-!

**Lemma 14.3 · Reversing a seam.** Reflecting the concatenation of two labelled words gives the reflected second word followed by the reflected first word.

**Proof.** Mapping d acts independently on the parts. Reversing the resulting concatenation exchanges their places and reverses each part internally.
-/

theorem linMirrorJoin (d : A → B) (xs ys : List A) :
    linMirror d (xs ++ ys) = linMirror d ys ++ linMirror d xs := by
  simp only [linMirror, List.map_append, List.reverse_append]

/-!

**Exercise 14.4 · Two reflections.** Apply label changes d and e in successive reflections. What is their net effect on the order and on individual labels?

**Solution.** A pointwise label change commutes with reversal. Move e past the first reversal and cancel the two reversals. Each original label is changed first by d and then by e. In a category, recovering order does not by itself supply an identification of a label with its double dual.
-/

theorem linMirrorTwice (d : A → B) (e : B → C) (xs : List A) :
    linMirror e (linMirror d xs) = xs.map (e ∘ d) := by
  simp [linMirror, List.map_reverse]

/-!
This last distinction explains why trace formulas require some care. A comparison of the double dual of a product with the product of double duals can be built from two order reversals. To compare each object with its own double dual still requires a further choice compatible with this product comparison.
-/

/-!
# 15. Closing a strand

We have a cup producing U ⊗ U∨ and a cap consuming U∨ ⊗ U. To close the output of f from U to U into a loop, the order of these two labels matters. If we could turn U into U∨∨ we could use the cap for U∨. This suggests the extra data needed for a trace.

A pivotal structure is a monoidal natural isomorphism j from the identity functor to double left duality. Naturality requires j(V)f = f∨∨j(U) for f from U to V. Monoidality requires j(I) to agree with the unit comparison and j(U ⊗ V) to agree with j(U) ⊗ j(V) under the double-dual comparison. Write the following composites in order of execution.

For one closure start with coev of U. Apply j(U)f on the first output and leave U∨ fixed. Finish with ev of U∨. For the opposite closure start with coev of U∨, leaving U∨ fixed and applying the inverse of j(U) followed by f on the other output. Finish with ev of U. Both give scalars. A spherical structure is a pivotal structure for which these two traces agree for every endomorphism. Taking f to be the identity gives the corresponding dimensions.

## The ordinary trace

In finite vector spaces let j send x to the functional on the dual that evaluates at x. It is natural since applying the dual of f to a functional means precomposing it with f. It is invertible by the finite basis computation. On pairs of vectors tested against pairs of dual basis elements the tensor comparison gives the product of the two evaluations, proving monoidality. Each closure of f now gives the sum of the diagonal entries of f in a basis. This also proves basis independence, since none of the structural arrows depends on the basis.

For rectangular matrices A and B of compatible opposite shapes, the trace of AB sums A(i,j)B(j,i) over all pairs. Exchanging the order of summation and commuting the two scalar factors gives the trace of BA, even when the sizes of the two identities differ. The next calculations specialize to the two labels of Chapter 11.
-/

def linTrace (m : LinMat) := m false false + m true true

/-!

**Proposition 15.1 · Cyclicity in the plane.** The trace of mn is the trace of nm.

**Proof.** On expansion each trace contains the two products of corresponding diagonal entries and the two crossed products of off-diagonal entries. Exchange the factors in every product and rearrange the four terms.
-/

theorem linCyclic (m n : LinMat) :
    linTrace (linMul m n) = linTrace (linMul n m) := by
  simp only [linTrace, linMul]
  ac_rfl

/-!

**Exercise 15.2 · Removing a change of coordinates.** If qp is the identity, show that p followed in the matrix expression by m and q gives a product pmq with the same trace as m. Use only the indicated one-sided identity.

**Solution.** Rotate the last factor to the front by cyclicity. Reassociate to expose qp and remove that identity. No cancellation on the opposite side is needed.
-/

theorem linTraceBasis (m p q : LinMat)
    (h : linMul q p = linDelta) :
    linTrace (linMul (linMul p m) q) = linTrace m := by
  rw [linCyclic, ← linMatrixAssoc, h, (linMatrixUnit m).1]

/-!

**Theorem 15.3 · Two independent loops.** The diagonal sum of a Kronecker product of two plane matrices equals the product of their traces.

**Proof.** A diagonal entry is indexed by one label i from the first plane and another j from the second. Its value is m(i,i)n(j,j). Each pair occurs once, so the double sum factors. This explains why the dimension of a tensor product multiplies.
-/

theorem linLoopProduct (m n : LinMat) :
    let k := linKron m n
    k false false false false + k false true false true +
      k true false true false + k true true true true =
        linTrace m * linTrace n := by
  simp only [linKron, linTrace, Int.add_mul, Int.mul_add]
  ac_rfl

/-!
## A sign on a closed loop

Now grade complex vector spaces by parity, with morphisms preserving the grading and tensor grades added modulo two. Decompose the double dual comparison by parity and multiply the ordinary j by minus one on the odd part. Naturality holds because all arrows respect parity. On a tensor of two odd vectors the two signs multiply to plus one, which is exactly the sign of the even tensor. The other three choices of grades give the same rule. Thus the modified j is pivotal.

The two closures still agree since each sign is its own inverse. The trace is the ordinary trace of the even part minus that of the odd part. With one even line and one odd line, an endomorphism preserving the grades is diagonal. In the next exercise compute the identity trace and contrast it with the trace obtained from the original pivotal structure.

**Exercise 15.4 · A nonzero object of dimension zero.** For the identity matrix on one even and one odd coordinate, compute the ordinary sum, the signed sum, and verify that the matrix is nonzero.

**Solution.** Each diagonal coefficient equals one. Their sum is two and their difference vanishes. The first diagonal entry already distinguishes the identity from the zero matrix. Thus with this choice of pivotal structure a categorical dimension cannot detect whether every object vanishes.
-/

theorem linSuper :
    linTrace linDelta = 2 ∧
    linDelta false false - linDelta true true = 0 ∧
    linDelta ≠ (fun _ _ => 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases congrFun (congrFun h false) false

/-!

**Exercise 15.5 · The role of naturality.** Can the same signed diagonal sum be cyclic for all endomorphisms of an ungraded plane? Test the two off-diagonal matrix units.

**Solution.** The product of the upper and lower matrix units projects onto the first coordinate. The reverse product projects onto the second. The signed sums are one and minus one, different over the integers. Both test arrows were excluded by grading. Allowing them would also violate naturality of the signed comparison.
-/

theorem linSignedFailure :
    let u := linAt ((0,1),(0,0))
    let v := linAt ((0,0),(1,0))
    let t := fun m : LinMat => m false false - m true true
    t (linMul u v) = 1 ∧ t (linMul v u) = -1 := by
  decide

/-!
# 16. A group acts on a tensor

Let G be a finite group. A representation over k is a vector space V with invertible linear maps ρ(g) satisfying ρ(1) = id and ρ(gh) = ρ(g)ρ(h). Morphisms are linear maps commuting with the actions, also called intertwiners. The vector space operations on such maps are inherited from all linear maps. Kernels and images are stable under the action, and quotients inherit the action by sending a class to the class of its translate. Thus kernels and cokernels are computed on underlying spaces. The resulting category Rep(G) is abelian. A chain of strict subobjects has length bounded by vector space dimension.

**Figure 16 · The ordinary flip.** For the diagonal group action, exchanging the two vector factors commutes with acting by the same g. The target has the two representation spaces in the opposite order.

Give V ⊗ W the diagonal action g(v ⊗ w) = gv ⊗ gw. The bifunctor law proves the group law. The unit is k with trivial action. The ordinary associator and unitors are equivariant by inspection on pure inputs, so their equations follow from those in vector spaces. To make evaluation invariant, let g act on a functional φ by precomposition with the action of the inverse of g. Indeed (gφ)(gv) = φ(v). Acting by g on the coevaluation tensor replaces a basis by its g-translate and the dual basis by its corresponding inverse transpose. Independence of the cup from the basis proves equivariance. Reversing the factors gives a right dual. This constructs a rigid tensor category in every characteristic.

## The fixed part of a space of maps

On the entire linear Hom space from V to W use the formula

(g ⋅ f)(v) = g(f(g inverse ⋅ v)).

Acting first by h and then by g puts the inverses in the order h inverse followed in the product by g inverse. Their product is the inverse of gh, as required. The formula also agrees with the tensor action on W ⊗ V∨ by testing a rank-one operator. A fixed f is an intertwiner, and conversely. We check this correspondence even for functions between sets with chosen invertible symmetries.
-/

structure LinPerm (U : Type) where
  act : U → U
  undo : U → U
  left : ∀ x, undo (act x) = x
  right : ∀ x, act (undo x) = x

def linConj (p : LinPerm A) (q : LinPerm B) (f : A → B) :=
  fun x => q.act (f (p.undo x))

def linAfter (p r : LinPerm A) : LinPerm A :=
  { act := p.act ∘ r.act
    undo := r.undo ∘ p.undo
    left := by
      intro x
      simp only [Function.comp_apply, p.left, r.left]
    right := by
      intro x
      simp only [Function.comp_apply, r.right, p.right] }

/-!

**Lemma 16.1 · A product of symmetries.** Conjugating a map twice is conjugation by the products in the same order at the source and target.

**Proof.** At the source undo the last symmetry first. At the target apply the first symmetry first. Expanding the two definitions gives the same order of four operations on each input.
-/

theorem linConjComp (p r : LinPerm A) (q s : LinPerm B)
    (f : A → B) :
    linConj p q (linConj r s f) =
      linConj (linAfter p r) (linAfter q s) f := by
  rfl

/-!

**Theorem 16.2 · Fixed maps.** The function f is fixed by conjugation with p and q exactly when it intertwines their forward actions.

**Proof.** Evaluate the fixed-map equality at p applied to x. The inverse then cancels p and gives the intertwining equation. Conversely apply the intertwining equation at the inverse image of x, using the other inverse law to recover x.
-/

theorem linFixed (p : LinPerm A) (q : LinPerm B) (f : A → B) :
    linConj p q f = f ↔ ∀ x, q.act (f x) = f (p.act x) := by
  constructor
  · intro h x
    have e := congrFun h (p.act x)
    simp only [linConj, p.left] at e
    exact e
  · intro h
    funext x
    unfold linConj
    rw [h, p.right]

/-!

**Exercise 16.3 · Composition stays fixed.** Suppose f and g are fixed under conjugation for consecutive pairs of symmetries, with the same symmetry on the middle object. Show that gf is fixed for the outer pair.

**Solution.** Use the intertwining criterion. Move the outer action through g, producing the middle action. Move that through f. The result is the action on the source of the composite.
-/

theorem linIntertwineComp (p : LinPerm A) (q : LinPerm B)
    (r : LinPerm C) (f : A → B) (g : B → C)
    (hf : linConj p q f = f) (hg : linConj q r g = g) :
    linConj p r (g ∘ f) = g ∘ f := by
  apply (linFixed p r _).mpr
  intro x
  simp only [Function.comp_apply]
  rw [(linFixed q r g).mp hg, (linFixed p q f).mp hf]

/-!

**Exercise 16.4 · Tensoring two intertwiners.** If f and g commute with their respective source and target symmetries, prove that their product map commutes with diagonal actions. Explain how the same test on pure tensors works for linear maps.

**Solution.** Compute the two output coordinates separately. The first equality is the intertwining law of f, and the second that of g. For linear maps these equalities give identical output factors on a pure tensor. Linearity then extends the equality to all sums of pure tensors.
-/

theorem linDiagonal (p : LinPerm A) (q : LinPerm B)
    (r : LinPerm C) (s : LinPerm D) (f : A → B) (g : C → D)
    (hf : linConj p q f = f) (hg : linConj r s g = g)
    (x : A × C) :
    pairMap q.act s.act (pairMap f g x) =
      pairMap f g (pairMap p.act r.act x) := by
  simp only [pairMap]
  rw [(linFixed p q f).mp hf, (linFixed r s g).mp hg]

/-!
## A concrete decomposition

For a transposition acting on the plane by exchanging coordinates, the diagonal vector (1,1) spans a trivial line and (1,−1) spans a sign line. If two is invertible then any (a,b) is the sum of (a+b)/2 times the first vector and (a−b)/2 times the second. The tensor square therefore has two trivial summands and two sign summands. Its fixed subspace has dimension two. The original fixed line tensored with itself accounts for only one of these. The other is precisely the contribution missed in Chapter 8.

In characteristic two the displayed vectors coincide. The fixed subspace is still the diagonal line, but there may no longer be an equivariant projection onto it. To decide whether this is an accident of coordinates, we need a criterion for an invariant complement.
-/

/-!
# 17. Averaging a projection

Let W be a subrepresentation of V, and i its inclusion. A linear retraction p from V to W with pi = id exists by extending a basis. It need not be equivariant. If it is, its kernel is an invariant complement. Indeed every v splits as i(pv) plus v − i(pv), and any i(w) in the kernel gives w = 0. Conversely projection along an invariant complement commutes with the group action. Finding such a retraction is equivalent to splitting the inclusion in Rep(G).

Suppose the group order n is invertible in k. In the space of maps from V to W replace p by the sum of all its G-translates divided by n. Denote this average by P. Acting on P by h merely replaces the index g by hg, a permutation of the finite indexing set. Hence P is fixed and Chapter 16 makes it equivariant. At i(w) each translated map gives g p i(g inverse ⋅ w) = w, using equivariance of i. The sum is nw. Division gives Pi = id.

Every subrepresentation thus has an invariant complement. A nonzero finite dimensional representation contains a nonzero subrepresentation of least positive dimension, which must be simple. Split it off and repeat on the complement. Strictly decreasing dimension makes the procedure stop, proving Maschke's theorem in this setting. The group order assumption entered once, when normalizing the average.

## The two-term calculation

For an involution on V and another on W write s and t for their actions. The average of p is obtained by taking the midpoint of p(x) and t(p(s(x))). We can isolate all uses of division by two in a single midpoint operation. In vector spaces it is (u+v)/2. Abstractly suppose it is symmetric, returns x on (x,x), and commutes with the target involution. The equivariance and retraction calculations need no other hypotheses. Linearity, when needed, follows separately in the vector space setting because the averaged maps are linear.
-/

structure LinMid (W : Type) (t : W → W) where
  mid : W → W → W
  symm : ∀ u v, mid u v = mid v u
  diag : ∀ u, mid u u = u
  compat : ∀ u v, t (mid u v) = mid (t u) (t v)

def linAvg (s : A → A) (t : B → B)
    (m : LinMid B t) (p : A → B) (x : A) :=
  m.mid (p x) (t (p (s x)))

/-!

**Proposition 17.1 · The two-term average intertwines.** For two involutions and a compatible midpoint on the target, the average of any map intertwines the involutions.

**Proof.** Applying s before averaging interchanges the two source evaluations, since s squared is the identity. Applying t after averaging moves t inside the midpoint and cancels the double t on the second component. The results are the same midpoint in opposite orders.
-/

theorem linAvgAction (s : A → A) (t : B → B)
    (hs : ∀ x, s (s x) = x) (ht : ∀ y, t (t y) = y)
    (m : LinMid B t) (p : A → B) (x : A) :
    linAvg s t m p (s x) = t (linAvg s t m p x) := by
  unfold linAvg
  rw [hs, m.compat, ht, m.symm]

/-!

**Lemma 17.2 · Retaining the restriction.** Suppose i intertwines the target action with the source action and p retracts i. Then the average still retracts i provided the target action squares to the identity.

**Proof.** On i(y) the first term returns y. Move s through i in the second term, remove p after i, and cancel the two target actions. Both entries now equal y. The diagonal rule gives y.
-/

theorem linAvgRetract (s : A → A) (t : B → B)
    (ht : ∀ y, t (t y) = y)
    (m : LinMid B t) (p : A → B) (i : B → A)
    (sub : ∀ y, s (i y) = i (t y)) (ret : ∀ y, p (i y) = y)
    (y : B) : linAvg s t m p (i y) = y := by
  unfold linAvg
  rw [ret, sub, ret, ht, m.diag]

/-!

**Exercise 17.3 · The Reynolds operator.** Show that averaging fixes an intertwining map. Conclude that averaging twice is equivalent to averaging once when both actions are involutions.

**Solution.** For an intertwiner, move the source action through p and cancel the two target actions. The two entries of the midpoint are now identical. Apply this result to the average itself, which intertwines by Proposition 17.1.
-/

theorem linAvgStable (s : A → A) (t : B → B)
    (hs : ∀ x, s (s x) = x) (ht : ∀ y, t (t y) = y)
    (m : LinMid B t) (p : A → B) :
    ((∀ x, p (s x) = t (p x)) → linAvg s t m p = p) ∧
    linAvg s t m (linAvg s t m p) = linAvg s t m p := by
  have fixes : ∀ q : A → B,
      (∀ x, q (s x) = t (q x)) → linAvg s t m q = q := by
    intro q h
    funext x
    unfold linAvg
    rw [h, ht, m.diag]
  exact ⟨fixes p, fixes _ (linAvgAction s t hs ht m p)⟩

/-!

**Exercise 17.4 · Could we choose a midpoint without addition?** Let the target be a pair of points and t interchange them. Can it carry any compatible symmetric midpoint?

**Solution.** The midpoint of the two distinct points must be fixed by t, since the inputs merely swap. Neither point is fixed. Even allowing a nonlinear operation does not supply this midpoint.
-/

theorem linNoMid : ¬ Nonempty (LinMid Bool Bool.not) := by
  rintro ⟨m⟩
  have e := m.compat false true
  change (!(m.mid false true)) = m.mid true false at e
  rw [m.symm true false] at e
  cases h : m.mid false true <;> rw [h] at e <;> contradiction

/-!
## Counting simple types

The regular representation kG has basis labelled by the elements of G and action by left multiplication. Every simple representation S is a quotient of it. Pick a nonzero vector x and send each basis element g to gx. Equivariance holds on the basis, and the nonzero image must equal S. In the semisimple situation decompose kG into finitely many simple summands. Some summand maps nontrivially to S. Its kernel must be zero and its image all of S, so it is isomorphic to S. There are thus finitely many simple types.

Moreover every epimorphism in this semisimple category splits, by taking a complement to its kernel. Composing with a section gives the lift required for projectivity. Over an algebraically closed field of characteristic zero these facts yield the familiar fusion category Rep(G).
-/

/-!
# 18. A short exact sequence that refuses to split

Work over the field with two elements. Let the group have generator s of order two. On a plane P choose basis u,v with s(u) = u and s(v) = v + u. In coordinates s(a,b) = (a+b,b). The square is the identity because u + u vanishes. This is the exchange representation of Chapter 16 in the basis u = (1,1), v = (0,1) of the original plane.

The line spanned by u is trivial. Projection onto the second coefficient gives a trivial quotient, so P has two trivial composition factors. The direct sum of two trivial lines has the same composition factors. Can the tensor category distinguish them? We will answer first with explicit maps and then with a tensor product.

The Boolean values false and true represent zero and one. Exclusive or is addition. Plain equality of functions suffices to exclude a section, since an equivariant linear section would in particular be an equivariant function.
-/

abbrev LinPlane := Bool × Bool

def linJordan (x : LinPlane) : LinPlane :=
  (xor x.1 x.2, x.2)

def linIncl (a : Bool) : LinPlane := (a,false)
def linQuot (x : LinPlane) := x.2

/-!

**Lemma 18.1 · A representation and two intertwiners.** The shear is an involution. The inclusion of the first coordinate and projection onto the second intertwine it with the trivial action.

**Proof.** Two steps add the second coordinate to the first twice. The two extra terms cancel. On the included line the added term is zero, and the second coordinate of every input is preserved. The formulas use only sums of coordinates and therefore define linear maps over this field.
-/

theorem linShearAction :
    (∀ x, linJordan (linJordan x) = x) ∧
    (∀ a, linJordan (linIncl a) = linIncl a) ∧
    ∀ x, linQuot (linJordan x) = linQuot x := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide
  · intro a
    cases a <;> decide

/-!

**Proposition 18.2 · Exact underlying spaces.** The inclusion is injective, the quotient map is surjective, and the image of the former is the kernel of the latter.

**Proof.** The first coordinate recovers the included element. Any desired second coordinate can be used with first coordinate zero. A pair has second coordinate zero precisely when it is the inclusion of its first coordinate. Combined with equivariance this proves exactness in the representation category.
-/

theorem linExactPlane :
    (∀ a b, linIncl a = linIncl b → a = b) ∧
    (∀ b, ∃ x, linQuot x = b) ∧
    ∀ x, (∃ a, linIncl a = x) ↔ linQuot x = false := by
  refine ⟨fun _ _ h => congrArg Prod.fst h,
    fun b => ⟨(false,b),rfl⟩, ?_⟩
  rintro ⟨a,b⟩
  constructor
  · rintro ⟨c,h⟩
    exact (congrArg Prod.snd h).symm
  · intro h
    exact ⟨a, Prod.ext rfl h.symm⟩

/-!

**Lemma 18.3 · The entire fixed space.** A pair is fixed by the shear if and only if its quotient coordinate vanishes.

**Proof.** The first coordinate must equal itself plus the second. Cancellation forces the second to be zero. Conversely adding zero does not change the pair.
-/

theorem linShearFixed (x : LinPlane) :
    linJordan x = x ↔ linQuot x = false := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

/-!

**Theorem 18.4 · No section.** No equivariant function of the trivial quotient into the plane is a section of the quotient map.

**Proof.** The image of one under such a function must be fixed. Its quotient is therefore zero by the lemma. A section would give quotient one instead. This proves nonsplitting in a category that still has duals and exact tensor functors.
-/

theorem linNoSection :
    ¬ ∃ j : Bool → LinPlane,
      (∀ a, linJordan (j a) = j a) ∧
      ∀ a, linQuot (j a) = a := by
  rintro ⟨j,eq,sec⟩
  have h := (linShearFixed _).mp (eq true)
  rw [sec] at h
  contradiction

/-!

**Exercise 18.5 · A failed lifting property.** The identity of the quotient is a map from a trivial line into a quotient. Prove that every equivariant function from the trivial line into P has zero composite with projection. Explain the consequence for projectivity.

**Solution.** Each value is fixed, so every value projects to zero. Function extensionality gives the claimed zero composite. The identity map cannot lift along this epimorphism. Hence the unit object fails the projectivity test. This is a sharper conclusion than the failure of one chosen basis to split the sequence.
-/

theorem linZeroLift (j : Bool → LinPlane)
    (eq : ∀ a, linJordan (j a) = j a) :
    linQuot ∘ j = fun _ => false := by
  funext a
  exact (linShearFixed _).mp (eq a)

/-!
## What tensoring does to the extension

Return to the exchange basis e,f. In the tensor square the simultaneous swap permutes the four basis tensors in two orbits. The first contains e ⊗ e and f ⊗ f. The second contains e ⊗ f and f ⊗ e. Each spans a copy of P. Thus P ⊗ P is isomorphic to P ⊕ P. The basis-level calculation is independent of the characteristic.

The next function performs the change of labels.
-/

def linOrbit (x : LinPlane) : LinPlane := (x.1, xor x.1 x.2)

/-!

**Exercise 18.6 · Labelling the two orbits.** Label e and f by the two Boolean values. Use an ordered pair consisting of the first label and the exclusive or of the labels as new coordinates. Prove that this relabelling is invertible and turns simultaneous exchange into exchange of the first coordinate alone.

**Solution.** The first label stays unchanged by the relabelling. Adding it again to the second coordinate recovers the previous second label. Simultaneous exchange adds one to each original label, which leaves their sum unchanged. The transformation therefore has the required intertwining property.
-/

theorem linOrbitChange (x : LinPlane) :
    linOrbit (linOrbit x) = x ∧
    linOrbit (!x.1,!x.2) = (!(linOrbit x).1,(linOrbit x).2) := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

/-!
Tensoring the nonsplit sequence with P preserves exactness and even splits this particular extension. To see the latter assertion, P is the regular representation in its exchange basis. An equivariant map out of the regular representation is specified freely by the image of its identity basis element. Given an epimorphism, lift that one vector and define all other images by translating the lift. The resulting map is linear and equivariant and lifts the original map. Thus P is projective. The tensored quotient is isomorphic to P, so its identity lifts and supplies a section.

The original sequence and a split one have identical composition-factor counts. Even the rule recording the tensor square as twice P descends to an equality of those counts. Recovering the extension itself demands more information. This is why the numerical calculation of Chapter 3 and the construction of a tensor category belong to different levels of the subject.
-/

/-!
# 19. Counting copies without choosing them

Take two copies of a simple object S and one copy of a different simple T. An invertible two by two matrix mixes the copies of S. It can send the first inclusion to the sum of both inclusions. A decomposition into individual summands depends on choices. Which part of this description survives a change of coordinates?

Throughout the next thirteen chapters the ground field is the complex numbers. A fusion category here is a rigid semisimple linear tensor category with simple unit, finitely many isomorphism classes of simple objects and finite-dimensional Hom spaces. Objects are finite direct sums of simples. The rank counts the classes of simples, including the unit. We choose representatives S i, writing e for the unit label.

A nonzero map between simples has zero kernel and full image, so is invertible. Each endomorphism algebra of a simple is therefore a finite-dimensional division algebra over the complex numbers. Left multiplication by an element f has a complex eigenvalue a. The element f minus a times the identity has a nonzero right annihilator and must vanish. This proves the scalar assertion in Schur's lemma.

## One test object at a time

Apply Hom from S i to a direct sum. Every copy of S i contributes one dimension and every inequivalent simple contributes zero. Thus the dimension of Hom from S i to M is the multiplicity of S i in M. The same argument with Hom into S i gives the same integer. These dimensions classify objects up to isomorphism since two decompositions with matching counts can be matched summand by summand.

Here is the two-label calculation. We use pairs for objects up to isomorphism. The dimension of a Hom space counts independent matrix entries, with rows and columns belonging to the same label. This pairing concerns linear maps. It is available before any fusion coefficients have been specified.
-/

def fusHom (p q : Mult) : Nat := p.1 * q.1 + p.2 * q.2

/-!

**Proposition 19.1 · Testing by simples.** The two tests by I and X recover a pair. Testing by every object therefore separates multiplicity pairs.

**Proof.** In the first test the coefficient of the first coordinate is one and the coefficient of the second is zero. In the other test these roles reverse. If all tests agree, use these two instances and reassemble the pair.
-/

theorem fusSimpleTests (p : Mult) :
    (fusHom I p, fusHom X p) = p ∧
    ∀ q, (∀ t, fusHom t p = fusHom t q) → p = q := by
  constructor
  · simp [fusHom, I, X]
  · intro q h
    have h₁ := h I
    have h₂ := h X
    simp [fusHom, I, X] at h₁ h₂
    exact Prod.ext h₁ h₂

/-!

**Exercise 19.2 · What one number forgets.** Find two different pairs of equal total length and equal endomorphism dimension which a test by I distinguishes. Require that both labels occur in each pair.

**Solution.** Exchange the multiplicities two and one. Length is their sum and the number of entries in the two square blocks is the sum of their squares. Both numbers are invariant under the exchange. Testing by I returns the first multiplicity, which changes.
-/

theorem fusBlindSpot :
    ∃ p q : Mult, 0 < p.1 ∧ 0 < p.2 ∧ 0 < q.1 ∧ 0 < q.2 ∧
      p.1 + p.2 = q.1 + q.2 ∧ fusHom p p = fusHom q q ∧
      fusHom I p ≠ fusHom I q := by
  exact ⟨(2,1), (1,2), by decide⟩

/-!

**Lemma 19.3 · Splitting the target.** The dimension of the space of maps into a sum is the sum of the two dimensions.

**Proof.** For each label, divide the rows of a matrix into those for the first target and those for the second. The two sets of entries can be assigned independently. Distribute each product over the row counts and then group the terms by target.
-/

theorem fusRows (p q r : Mult) :
    fusHom p (add q r) = fusHom p q + fusHom p r := by
  simp only [fusHom, add, Nat.mul_add]
  ac_rfl

/-!

**Exercise 19.4 · Recognizing simplicity.** In this semisimple model recover the simple classes using only the dimension of the endomorphism space.

**Solution.** A sum of two natural squares can equal one only if both entries are at most one. Indeed each natural number is at most its square by considering zero and then multiplying the inequality one at most n by n. Testing the four remaining pairs gives precisely the two simple classes.
-/

theorem fusOneBlock (p : Mult) :
    fusHom p p = 1 ↔ p = I ∨ p = X := by
  have bound (n : Nat) : n ≤ n * n := by
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      simpa using Nat.mul_le_mul_right (n+1)
        (show 1 ≤ n+1 by omega)
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    change a*a + b*b = 1 at h
    have ha := bound a
    have hb := bound b
    have aa : a = 0 ∨ a = 1 := by omega
    have bb : b = 0 ∨ b = 1 := by omega
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;>
      first | decide | (simp at h)
  · rintro (h | h) <;> rw [h] <;> decide

/-!
Outside a semisimple category this last test needs care. A representation of a single arrow between two vertices can have a copy of the field at both ends and identity as its arrow. Its endomorphisms are pairs of scalars forced to agree. Yet zero at the source and the full space at the target form a proper nonzero subrepresentation. The calculation of a scalar endomorphism ring alone cannot supply a splitting.

# 20. The positive cone and its completion

The Grothendieck group of an abelian category is generated by the classes of objects with a relation for each short exact sequence. The class of the middle term equals the sum of the outer classes. For a fusion category all these sequences split. Each multiplicity test from Chapter 19 respects the relations and gives a homomorphism to the integers. Applied to the list of simple classes the tests give the identity matrix. Since the simples also span, these classes are an integral basis.

Multiplication comes from tensoring. Additivity in each variable respects split sequences. Associativity and the unit laws hold on classes because the structural maps are isomorphisms. We write K₀ for this ring. A product may depend on the order of its inputs. A braiding would provide isomorphisms reversing them, but a commutative ring alone supplies no such maps.

## Differences and cancellation

For a single label represent a virtual multiplicity by a pair of natural numbers. The first entry is a credit and the second a debit. Declare two representatives equivalent if the first credit plus the second debit equals the second credit plus the first debit. This avoids truncated subtraction. For a whole object do the calculation once at each label.
-/

def fusEq (p q : Mult) : Prop := p.1 + q.2 = q.1 + p.2

def fusValue (p : Mult) : Int := (p.1 : Int) - (p.2 : Int)

/-!

**Theorem 20.1 · An integer coordinate.** Two records are equivalent precisely when their integer differences agree. In particular the relation is transitive.

**Proof.** Cast the equality of the two cross sums into the integers. Moving the debit terms to opposite sides gives equality of differences. Reverse these steps and use injectivity of the natural inclusion for the converse. Two successive equalities of differences compose.
-/

theorem fusDifference (p q : Mult) :
    fusEq p q ↔ fusValue p = fusValue q := by
  unfold fusEq fusValue
  omega

/-!

**Exercise 20.2 · Stabilization.** Show directly that equivalent pairs become identical after adding possibly different diagonal pairs to them. Establish the converse too.

**Solution.** To the first pair add the second debit in both positions. To the second pair add the first debit in both positions. The new credits are equal by hypothesis and the debits are equal by commutativity. Conversely each diagonal addition preserves the integer difference.
-/

theorem fusCommonLift (p q : Mult) :
    fusEq p q ↔ ∃ a b, add p (a,a) = add q (b,b) := by
  unfold fusEq add
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨q.2, p.2, h, Nat.add_comm _ _⟩
  · rintro ⟨a,b,ha,hb⟩
    omega

/-!
A product of two formal differences has positive terms credit times credit and debit times debit. Its negative terms are the two mixed products. At the level of objects this same rule extends the multiplication of actual classes to their group completion. To check independence of representatives it suffices first to add the same object to both sides of one difference. This adds identical summands to the positive and negative parts of the product. Chapter 20's stabilization argument then relates any two choices.
-/

def fusSigned (p q : Mult) : Mult :=
  (p.1*q.1 + p.2*q.2, p.1*q.2 + p.2*q.1)

/-!

**Proposition 20.3 · Multiplying records.** The integer value of the signed product is the product of the two values.

**Proof.** Expand the product of differences by distributivity. After the two sign changes cancel in the last term, group the two positive terms and subtract the two negative terms. Casts from the natural numbers respect each sum and product.
-/

theorem fusSignedProduct (p q : Mult) :
    fusValue (fusSigned p q) = fusValue p * fusValue q := by
  simp only [fusValue, fusSigned, Int.natCast_add,
    Int.natCast_mul, Int.sub_mul, Int.mul_sub]
  omega

/-!

**Exercise 20.4 · A virtual inverse.** In the Fibonacci ring find a virtual object whose product with X is the unit. Explain how this fits the image calculation in Chapter 4.

**Solution.** Take X minus I. Multiplying by X produces I plus X minus X, which has coordinates one and zero after cancellation. The formal difference has a negative unit coefficient. It lies outside the cone of actual objects. The following certificate compares the two sides before subtraction by moving the debit to the right.
-/

theorem fusOutside :
    fuse X X = add I (fuse I X) ∧ ¬ ∃ p, fuse p X = I := by
  exact ⟨rfl, cancelOnly.2⟩

/-!
Forgetting the cone would hide this distinction. An isomorphism of abstract rings need not carry simple classes to simple classes. A tensor equivalence preserves sums and takes simples to simples, and therefore preserves the distinguished basis. When testing a proposed equivalence, record the unit and the basis along with the multiplication table.
-/

/-!
# 21. Frobenius reciprocity

If Z occurs twice in X tensor Y, where else must a two appear in the table? Draw one arrow from Z to X tensor Y and bend its X leg down to the source. The new arrow goes from the dual of X tensored with Z to Y. The inverse operation uses a cup, and straightening the two bends proves that the maps of Hom spaces are inverse. The same construction works on the other side with the opposite dual.

Dualizing is a contravariant equivalence and takes simples to simples. At the level of simple classes the two duals agree. Indeed the unit is a summand of X tensor its left dual by the nonzero cup. Projection onto that summand gives a nonzero map to the unit. By the other adjunction this identifies the left dual with the right dual, using simplicity. Thus the permutation of simple labels induced by taking duals is involutive. A natural monoidal identification with double duals would require further data.

Write N(x,y,z) for the multiplicity of z in xy, reserving juxtaposition for the product of classes. The bend and Chapter 19 give N(x,y,z) = N(x′,z,y) = N(z,y′,x), where a prime denotes duality. In particular N(x,y,e) equals one for y equal to x′ and zero otherwise. This locates the dual of each simple by inspecting only the unit coefficients.

## A calculation with a trace

Let t read off the coefficient of the unit. On simple products t(xy) = t(yx) since duality is involutive. Extend by bilinearity. Also t(x′) = t(x) and the dual reverses products. The coefficient of z in a class w is t(wz′), by the unit coefficient test. We can now recover reciprocity using just products and t. The record below asks only for laws used in this calculation. Its elements may stand for whole positive classes.
-/

structure FusTrace (T : Type) where
  mul : T → T → T
  star : T → T
  read : T → Nat
  regroup : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  reverse : ∀ a b, star (mul a b) = mul (star b) (star a)
  twice : ∀ a, star (star a) = a
  reflect : ∀ a, read (star a) = read a
  rotate : ∀ a b, read (mul a b) = read (mul b a)

def fusN {T : Type} (r : FusTrace T) (x y z : T) : Nat :=
  r.read (r.mul (r.mul x y) (r.star z))

/-!

**Lemma 21.1 · Turn the vertex over.** Dualizing all three labels and reversing the two inputs preserves the coefficient read by this trace.

**Proof.** Insert a dual around the entire product inside the trace. The output dual disappears when dualized again. Move the resulting output label to the end by cyclicity and expand the dual of the input product.
-/

theorem fusReflection {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y z = fusN r (r.star y) (r.star x) (r.star z) := by
  unfold fusN
  rw [← r.reflect, r.reverse, r.rotate, r.reverse x y]

/-!

**Proposition 21.2 · Bend the left input.** The coefficient at x, y, z is the coefficient at the dual of x, z, y in that order.

**Proof.** Reflect the vertex. In the resulting triple the first two factors are the duals of y and x, followed by z. Associate to the right and rotate the dual of y past the other two factors. This yields precisely the promised trace.
-/

theorem fusBendLeft {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y z = fusN r (r.star x) z y := by
  rw [fusReflection]
  unfold fusN
  rw [r.twice, r.regroup, r.rotate]

/-!

**Exercise 21.3 · Bend the right input.** Find a direct trace derivation for the equality with the coefficient at z, the dual of y, x.

**Solution.** This time reflect the entire product inside the trace and leave its factors where they land. Their order is z, the dual of y, the dual of x. Reassociate to expose the first two factors as the new inputs.
-/

theorem fusBendRight {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y z = fusN r z (r.star y) x := by
  unfold fusN
  rw [← r.reflect, r.reverse, r.twice, r.reverse, r.regroup z]

/-!

**Exercise 21.4 · An oriented triangle.** If the inputs are x and y and the output is the dual of z, rotate x, y, z cyclically and prove that the coefficient is unchanged. Explain why a transposition would require care.

**Solution.** The three factors in the trace are exactly x, y, z. Regroup the last two and move x from first to last. A transposition can change the result. In a nonabelian group take noncommuting x and y with z inverse to xy. The product yxz is then different from the identity. Chapter 24 realizes this as an actual fusion table.
-/

theorem fusCyclic {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y (r.star z) = fusN r y z (r.star x) := by
  unfold fusN
  rw [r.twice, r.twice, r.regroup, r.rotate]

/-!
# 22. Reading a fusion matrix

Fix an ordered list of simple labels. The column indexed by y of L x records the decomposition of xy. Its entry in row z is N(x,y,z). This convention makes L x act on a column of multiplicities by left multiplication. The matrix R y acts by multiplication on the right. Using a row vector convention instead would transpose every matrix and reverse the order in each composite.

For example L X for the Fibonacci rule has columns (0,1) and (1,1). The columns of its square are (1,1) and (1,2). We recognize the sum of the identity and L X. Chapter 3 identified the underlying multiplication. Here the matrix relation makes the same law accessible through paths in a graph.

## The two actions

The column indexed by w in L x times L y gives the decomposition of x times the product yw. Associativity allows the other grouping, so L x times L y is the sum over z of N(x,y,z) times L z. For right multiplication the input met first ends up closest to the original vector. Hence R x times R y equals right multiplication by yx. These identities hold over the real span of the basis as well. In Lean we work on the classes themselves, where no scalar extension is needed.
-/

def fusL {T : Type} (r : FusTrace T) (x : T) := r.mul x

def fusR {T : Type} (r : FusTrace T) (x y : T) := r.mul y x

/-!

**Theorem 22.1 · Commuting actions.** Left multiplication by x commutes with right multiplication by y, including when xy and yx differ.

**Proof.** On input w the two outputs have the same factors x, w, y. The only difference is the parenthesization. Apply associativity in the required direction and use function extensionality.
-/

theorem fusTwoHands {T : Type} (r : FusTrace T) (x y : T) :
    fusL r x ∘ fusR r y = fusR r y ∘ fusL r x := by
  funext w
  exact (r.regroup x w y).symm

/-!

**Exercise 22.2 · The order of a composite.** Write both left and right action composition laws as function equalities. Which product appears on the right of each equation?

**Solution.** Apply each composite to w, starting with the function nearest the input. On the left the order is x, y, w. On the right it is w, y, x. Rebracket these triples to obtain one multiplication in each case.
-/

theorem fusActionOrder {T : Type} (r : FusTrace T) (x y : T) :
    fusL r x ∘ fusL r y = fusL r (r.mul x y) ∧
    fusR r x ∘ fusR r y = fusR r (r.mul y x) := by
  constructor
  · funext w
    exact (r.regroup x y w).symm
  · funext w
    exact r.regroup w y x

/-!

**Corollary 22.3 · The transpose test.** For a self-dual x the array with row z and column y given by the trace coefficient at x, y, z is symmetric.

**Proof.** Bending the left input exchanges the row and the column and replaces x by its dual. Substitute the given self-duality. In general this argument says that the transpose of the left fusion matrix belongs to the dual label.
-/

theorem fusSymmetry {T : Type} (r : FusTrace T) (x : T)
    (hx : r.star x = x) (y z : T) :
    fusN r x y z = fusN r x z y := by
  rw [fusBendLeft, hx]

/-!

**Exercise 22.4 · Recovering the label.** Suppose e is a right identity. Prove that knowing the left action on all inputs determines the element acting.

**Solution.** Read the column at the unit. Its outputs are the two elements under comparison, since multiplication on the right by e fixes them. Equality of functions gives equality at this particular argument.
-/

theorem fusReadUnit {T : Type} (r : FusTrace T) (e : T)
    (he : ∀ a, r.mul a e = a) (x y : T)
    (h : fusL r x = fusL r y) : x = y := by
  have same := congrFun h e
  change r.mul x e = r.mul y e at same
  rw [he, he] at same
  exact same

/-!
The graph of a single matrix can be disconnected. For a group table the orbits of multiplication by one element need not cover the group in a single cycle. The sum of all left matrices has a stronger property. For any y and z the product of z with the dual of y is nonzero. Otherwise multiplying once more by y would give zero even though the result has z as a direct summand. Pick a constituent x of that nonzero product and use right reciprocity. It gives a positive contribution to row z and column y of L x. The sum therefore has every entry strictly positive. The right matrices satisfy the same argument with the sides reversed.
-/

/-!
# 23. A positive dimension for every simple

The unsuccessful integer test in Chapter 5 leaves open which number system will work uniformly. Enlarge the coefficients to the real numbers. We seek a unital ring homomorphism d from the Grothendieck ring to the reals with strictly positive values on all simple classes. Positivity concerns the distinguished basis. A difference of actual objects may have negative value.

## Why one ray works for every matrix

Let B be the sum of the right multiplication matrices of all simples. By Chapter 22 every entry is positive. We use the Perron theorem for positive real matrices. It supplies a positive column v for the spectral radius of B, with one-dimensional eigenspace. The left matrices commute with B. Thus L x sends v into the same eigenspace. This image is nonnegative and nonzero, since the unit column of L x is nonzero and v has positive unit coordinate. Write L x applied to v as d(x) times v. Then d(x) is strictly positive.

Extend by linearity. Applying a product of two left matrices to v multiplies their eigenvalues, while the product matrix represents the product class. Thus d is multiplicative, and the unit acts as the identity. This constructs a dimension even when the left matrices fail to commute with one another. The choice of right matrices in B is essential to this argument.

For a nonnegative matrix A with Av = av and v strictly positive, any complex eigenvector w with eigenvalue b satisfies the following bound. Choose i maximizing the ratio of the modulus of w at i to the value of v there. Call this maximum c, which is positive. The triangle inequality gives the modulus of b times the modulus of w at i at most c times the i coordinate of Av. Dividing by c times the i coordinate of v gives the modulus of b at most a. Thus a is the spectral radius. In particular d(x) is the spectral radius of L x. This number is called its Frobenius–Perron dimension.

Any positive dimension also gives a positive row eigenvector for each L x, by evaluating each column. Apply the same bound to the transpose. Since transposition preserves the characteristic polynomial, its spectral radius is unchanged. This proves uniqueness. It also proves d(x′) = d(x) by reciprocity. Each d(x) is an algebraic integer since it satisfies the monic characteristic polynomial of an integer matrix.

## The regular element

Normalize v to have unit coordinate one. The unit coordinate of L x applied to v is the coordinate of v indexed by the dual of x. Hence that coordinate equals d(x). It follows that v is the sum of the basis classes weighted by their own dimensions. Reversing products and using duality shows that right multiplication by x scales the same element by d(x). We call v the regular element. It need not be represented by an object. Evaluating d on it gives the sum of the squares of the simple dimensions, denoted FPdim of the category.

Here are several arithmetic consequences in the special case of integral dimensions. We encode a decomposition of x times its dual by singling out the unit and listing the dimensions of the other summands. Allow repetitions in this list.
-/

structure FusBudget where
  size : Nat
  others : List Nat
  positive : ∀ n, n ∈ others → 0 < n
  balance : size * size = 1 + others.sum

/-!

**Lemma 23.1 · No invisible constituent.** Every nonempty list of strictly positive natural dimensions has positive sum.

**Proof.** Write the list as a head and a tail. The head is positive by the hypothesis and the tail sum is nonnegative. The empty list is excluded.
-/

theorem fusPositiveList (l : List Nat)
    (hp : ∀ n, n ∈ l → 0 < n) (h : l ≠ []) : 0 < l.sum := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons x xs =>
    have hx := hp x (by simp)
    rw [List.sum_cons]
    omega

/-!

**Proposition 23.2 · Detecting invertibility.** In an integral budget the size equals one precisely when there are no other constituents.

**Proof.** If the size is one the balance equation leaves zero sum for all remaining terms, contradicting the preceding lemma unless the list is empty. Conversely the empty list forces the natural square to be one. Each factor is then one.
-/

theorem fusUnitBudget (b : FusBudget) :
    b.size = 1 ↔ b.others = [] := by
  have eq := b.balance
  constructor
  · intro h
    rw [h] at eq
    by_cases empty : b.others = []
    · exact empty
    · have strictly := fusPositiveList _ b.positive empty
      omega
  · intro h
    rw [h] at eq
    change b.size * b.size = 1 at eq
    have low : 1 ≤ b.size := by
      by_cases hz : b.size = 0
      · simp [hz] at eq
      · omega
    have high := Nat.mul_le_mul_right b.size low
    rw [Nat.one_mul, eq] at high
    omega

/-!
The real argument is identical with positive real summands. The square of d(x) is at least one, with equality exactly when the product with the dual has no extra constituent. Applying the same argument to the dual gives both inverse laws, so dimension one characterizes invertible simples.

**Exercise 23.3 · The size of a decomposition.** Bound the number of extra summands, counting repeats, using the sum of their positive integral dimensions.

**Solution.** Induct on the list. Each new entry increases the length by one and the sum by at least one. Restrict positivity to the tail for the induction step.
-/

theorem fusLengthBound (l : List Nat)
    (hp : ∀ n, n ∈ l → 0 < n) : l.length ≤ l.sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := hp x (by simp)
    have tail := ih (fun n h => hp n (List.mem_cons_of_mem x h))
    rw [List.sum_cons, List.length_cons]
    omega

/-!

**Exercise 23.4 · A two-dimensional simple.** Its product with its dual already contains the unit and a simple of dimension two. Determine the remaining list of positive integer dimensions, assuming those specified summands have each been removed once.

**Solution.** The product has dimension four. After removing the unit and a contribution of two we have one left. The length bound permits at most one remaining entry, and the sum rules out an empty list. The single entry must be one.
-/

theorem fusTwoBudget (l : List Nat)
    (hp : ∀ n, n ∈ l → 0 < n)
    (h : 2*2 = 1 + 2 + l.sum) : l = [1] := by
  have limit := fusLengthBound l hp
  match l with
  | [] => contradiction
  | [x] =>
    simp at h
    have hx : x = 1 := by omega
    rw [hx]
  | x :: y :: ys =>
    simp at limit
    rw [List.sum_cons, List.sum_cons] at h
    omega

/-!
# 24. When each column is a permutation

A fusion category is pointed if every simple is invertible. Tensoring by an invertible object is an equivalence, with inverse given by tensoring on the same side by its inverse. Equivalences take simples to simples. The simple classes therefore form a finite group under multiplication, with duality giving inversion. Left multiplication permutes the basis and its permutation matrix is invertible over the natural numbers. In particular every simple has Frobenius–Perron dimension one, and the category has dimension equal to its rank.

Conversely take a finite group G. Here a G-graded vector space is a family of finite-dimensional complex vector spaces indexed by G. Morphisms respect degrees. Define degree k of the tensor product as the direct sum of the tensor products of components of degrees g and h over all ordered pairs with gh = k. A one-dimensional space supported at the identity is the unit. The ordinary associator respects degrees by the group law. Its pentagon holds on pure tensors in each homogeneous summand. The dual has component at g given by the vector space dual of the original component at the inverse of g. Evaluation pairs inverse degrees, and coevaluation is the sum of the ordinary cups. Straightening on each component proves rigidity.

Each graded object is the direct sum of its homogeneous pieces, each of which splits into lines. Hence the simples are the lines concentrated at individual group elements. This constructs the pointed fusion category usually written Vec with subscript G. Its Grothendieck ring is the integral group ring.

## Multiplication without coordinates

We keep the group laws below and drop finiteness since none of the next arguments uses it. The record also works as a specification for the table of a pointed fusion category.
-/

structure FusGroup (T : Type) where
  prod : T → T → T
  e : T
  rev : T → T
  assoc : ∀ x y z, prod (prod x y) z = prod x (prod y z)
  first : ∀ x, prod e x = x
  last : ∀ x, prod x e = x
  undo : ∀ x, prod (rev x) x = e
  cancel : ∀ x, prod x (rev x) = e

/-!

**Lemma 24.1 · Left translation.** For each x the equation xy = z has a unique solution y. Its label is the inverse of x times z.

**Proof.** Multiply the equation on the left by the inverse of x and regroup. For the reverse implication, substitute the proposed solution and associate the inverse with x before applying the unit law.
-/

theorem fusTranslation {T : Type} (g : FusGroup T) (x y z : T) :
    g.prod x y = z ↔ y = g.prod (g.rev x) z := by
  constructor
  · intro h
    rw [← h, ← g.assoc, g.undo, g.first]
  · intro h
    rw [h, ← g.assoc, g.cancel, g.first]

/-!

**Exercise 24.2 · Uniqueness of the inverse.** Show that a label on the right multiplying x to the unit is already forced to be its inverse. Deduce that inversion is involutive.

**Solution.** Apply the translation lemma with output the unit. Simplify the resulting right unit. For the second assertion use x as a right inverse of its own inverse and apply the first assertion there.
-/

theorem fusGroupDual {T : Type} (g : FusGroup T) (x : T) :
    (∀ y, g.prod x y = g.e → y = g.rev x) ∧
    g.rev (g.rev x) = x := by
  have one (a b : T) (h : g.prod a b = g.e) : b = g.rev a := by
    rw [(fusTranslation g a b g.e).mp h, g.last]
  exact ⟨one x, (one (g.rev x) x (g.undo x)).symm⟩

/-!

**Theorem 24.3 · A necessary test for a braiding.** Suppose there is a map from the labels into the simple classes which distinguishes all labels and assigns equal classes to xy and yx for every pair. Then the label group is abelian.

**Proof.** For each pair the two products have equal images. Injectivity identifies the products. In the graded category, a braiding on two homogeneous lines gives exactly the indicated equality of classes. For the ordinary associator of this construction an abelian group also suffices, since flipping homogeneous factors then preserves degree and the ordinary hexagons apply.
-/

theorem fusPointedSwap {T U : Type} (g : FusGroup T) (f : T → U)
    (hf : ∀ a b, f a = f b → a = b)
    (swap : ∀ a b, f (g.prod a b) = f (g.prod b a)) :
    ∀ a b, g.prod a b = g.prod b a := by
  intro a b
  exact hf _ _ (swap a b)

/-!

**Exercise 24.4 · Which vertex moved?** Let xy differ from yx. Find a third label z so that xyz is the unit while yxz is not.

**Solution.** Choose the inverse of xy. The first equation is immediate. If the second held, right multiplication by xy would identify yx with xy. Regroup to cancel the adjacent inverse pair.
-/

theorem fusOriented {T : Type} (g : FusGroup T) (x y : T)
    (hne : g.prod x y ≠ g.prod y x) :
    ∃ z, g.prod (g.prod x y) z = g.e ∧
      g.prod (g.prod y x) z ≠ g.e := by
  refine ⟨g.rev (g.prod x y), g.cancel _, ?_⟩
  intro h
  have k := congrArg (fun a => g.prod a (g.prod x y)) h
  rw [g.assoc, g.undo, g.last, g.first] at k
  exact hne k.symm

/-!
The finite group of permutations of three letters provides a concrete pair. Take the transpositions of the first two and the last two letters. With the rightmost permutation applied first their products move the first letter to the second and third respectively. In the next chapter we use the same group in a construction that does admit a symmetric braiding.
-/

/-!
# 25. The standard plane of the symmetric group

The group of permutations of three letters has six elements. In Vec graded by this group we found six invertible simple classes. In its category of finite-dimensional complex representations there will be three simple classes, one with dimension two. We compute the whole fusion table from three traces.

In the permutation representation on triples of scalars the constant vectors form a trivial line. The plane V on which the sum of the three coordinates is zero is invariant and complementary to that line. A permutation matrix has trace equal to the number of fixed letters. In the order identity, transposition, three-cycle, the traces on V are therefore 2, 0, −1. The trivial representation has character 1, 1, 1 and the sign representation has character 1, −1, 1.

## Why a character calculation suffices

For representations U and W the invariant part of the space of linear maps from U to W consists of intertwiners. The average over the group is an idempotent onto that subspace, so its trace is the dimension we seek. The action of g on a matrix f sends it to the matrix obtained by multiplying on the left by W(g) and on the right by U(g inverse). In matrix units the diagonal coefficients are all products of one diagonal entry from each multiplying matrix. Their sum is the product of the two traces. In our group every element is conjugate to its inverse, so either trace can be read at g itself.

There are one, three and two elements respectively in the three classes. The following pairing retains the numerator of the average. The integer entries suffice for these characters. The names trivial, sign and plane refer to the three representations already constructed.
-/

abbrev FusChar := Int × Int × Int

def fusTriv : FusChar := (1,1,1)
def fusSign : FusChar := (1,-1,1)
def fusPlane : FusChar := (2,0,-1)

def fusPair (u v : FusChar) :=
  u.1*v.1 + 3*u.2.1*v.2.1 + 2*u.2.2*v.2.2

def fusTimes (u v : FusChar) : FusChar :=
  (u.1*v.1, u.2.1*v.2.1, u.2.2*v.2.2)

/-!

**Example 25.1 · Orthogonality.** Each of the three diagonal numerators equals six and the three distinct off-diagonal pairs have numerator zero.

**Proof.** The two lines give the sum of the class sizes on the diagonal. The plane contributes four, zero and two. The two lines against each other give one minus three plus two. Pairing either line with the plane gives two minus two.
-/

theorem fusOrthogonal :
    fusPair fusTriv fusTriv = 6 ∧ fusPair fusSign fusSign = 6 ∧
    fusPair fusPlane fusPlane = 6 ∧ fusPair fusTriv fusSign = 0 ∧
    fusPair fusTriv fusPlane = 0 ∧ fusPair fusSign fusPlane = 0 := by
  decide

/-!
Dividing by six gives endomorphism dimension one and no intertwiners between different entries. Semisimplicity therefore proves simplicity and inequivalence. The three characters form a basis of the three-dimensional space of class functions by orthogonality. A further simple would have a character orthogonal to every basis vector, hence zero. At the identity that character must have positive dimension, a contradiction.

**Exercise 25.2 · The action of the sign.** Determine the products of the sign character with itself and with the plane character.

**Solution.** The square has all entries one. In the plane character the only entry that would change sign is zero. Thus the sign interchanges the two lines and fixes the plane.
-/

theorem fusSignAction :
    fusTimes fusSign fusSign = fusTriv ∧
    fusTimes fusSign fusPlane = fusPlane := by
  decide

/-!

**Proposition 25.3 · The square of the plane.** The three multiplicity numerators for the tensor square of V are all six.

**Proof.** Its character is 4, 0, 1 by the trace rule for tensor products. Against either line we obtain four plus two. Against the plane we get eight minus two. The resulting decomposition contains the two lines and the plane once each, accounting for all four dimensions.
-/

theorem fusPlaneChannels :
    let w := fusTimes fusPlane fusPlane
    fusPair fusTriv w = 6 ∧ fusPair fusSign w = 6 ∧
      fusPair fusPlane w = 6 := by
  decide

/-!
The flip of the two factors commutes with the diagonal group action. On the antisymmetric line its character is the determinant of the plane, namely the sign, since the determinant on the complementary trivial line is one. Thus the symmetric square is the sum of the trivial line and the plane. This identifies the two parts of the tensor square using information beyond the multiplication table.
-/

abbrev FusTriple := Nat × Nat × Nat

def fusPlaneStep (p : FusTriple) : FusTriple :=
  (p.2.2, p.2.2, p.1 + p.2.1 + p.2.2)

/-!

**Exercise 25.4 · The exact information loss.** Multiply an arbitrary object by V. Which initial multiplicities can be reconstructed from the result?

**Solution.** Each old copy of V contributes one copy of each line and one plane. Each old line contributes one plane. Thus the result records the old plane count and the sum of the line counts. Cancellation of the plane count in a sum proves necessity. Substitution proves sufficiency. In particular neither line count can be recovered individually in general.
-/

theorem fusPlaneFiber (p q : FusTriple) :
    fusPlaneStep p = fusPlaneStep q ↔
    p.2.2 = q.2.2 ∧ p.1 + p.2.1 = q.1 + q.2.1 := by
  simp only [fusPlaneStep, Prod.mk.injEq]
  omega

/-!

**Example 25.5 · The regular representation.** The multiplicity vector with entries one, one, two is scaled by two under multiplication by the plane.

**Proof.** Both line entries become two. The sum of the old counts is four and is the new plane count. This vector belongs to the regular representation because its character, formed from those multiplicities, takes value six at the identity and zero elsewhere. Left translation of the group basis has just those fixed point counts.
-/

theorem fusRegularPlane :
    fusPlaneStep (1,1,2) = (2,2,4) ∧
    fusPlaneStep (1,0,0) = fusPlaneStep (0,1,0) := by
  decide

/-!
# 26. An infinite list of rank two tables

Return to a category with just two simple classes I and X. Duality fixes the unit, so it fixes X as well. The coefficient of the unit in the square of X must be one. Its other coefficient is some nonnegative integer m. Consequently every possible multiplication table is given by the single relation X squared equals I plus m copies of X.

For each m the quotient of the integral polynomial ring by the monic polynomial t squared minus mt minus one is free with basis the classes of one and t, by division with remainder. Its basis products have nonnegative coefficients. The identity on this commutative ring acts as duality and the unit test for a based ring holds. We have constructed an infinite list of based rings. The question of which arise from fusion categories is sharper.

## The regular action as a two-step recurrence

Multiplication by X sends the pair (a,b) to (b,a+mb). Start with this transformation and extend the action to a general first input (a,b) by taking a copies of the identity and b copies of the transformation. This organization of the formula is useful for checking which part of the calculation depends on m.
-/

def fusStep (m : Nat) (p : Mult) : Mult :=
  (p.2, p.1 + m*p.2)

def fusRank (m : Nat) (p q : Mult) : Mult :=
  (p.1*q.1 + p.2*q.2, p.1*q.2 + p.2*q.1 + m*p.2*q.2)

/-!

**Lemma 26.1 · The generator.** Left multiplication by X is the indicated transformation, and multiplication by I fixes every pair.

**Proof.** Substitute the two coordinates of each basis element into the formula. The second coordinate for X includes m choices for a pair of nonunit inputs. For I all terms involving its second coordinate disappear.
-/

theorem fusBasisAction (m : Nat) (p : Mult) :
    fusRank m X p = fusStep m p ∧ fusRank m I p = p := by
  simp [fusRank, fusStep, I, X]

/-!

**Theorem 26.2 · Associativity for every parameter.** Either grouping of three pairs gives the same pair for every natural number m.

**Proof.** In a product of three basis entries there is only one difficult case, three X inputs. The intermediate unit contributes one X, and m intermediate copies of X contribute m units and m squared copies of X. The same counts occur from either side. Distributing over all choices of basis inputs proves the result. The code performs the distribution and rearranges the products and sums.
-/

theorem fusAnyParameter (m : Nat) (p q r : Mult) :
    fusRank m (fusRank m p q) r = fusRank m p (fusRank m q r) := by
  apply Prod.ext <;>
    simp only [fusRank, Nat.mul_add, Nat.add_mul] <;> ac_rfl

/-!

**Exercise 26.3 · Test the recurrence on any input.** Express two steps as the original input plus m times the result of one step.

**Solution.** If the original entries are a and b, the first new entry after two steps is a plus mb. The second is b plus m times the previous second entry. These are the two entries in the proposed sum.
-/

theorem fusTwoSteps (m : Nat) (p : Mult) :
    fusStep m (fusStep m p) =
      add p (m*(fusStep m p).1, m*(fusStep m p).2) := by
  rfl

/-!
The positive dimension d of X must be the positive root of the same polynomial. Solving gives half the sum of m and the square root of m squared plus four. For positive m this lies strictly between m and m plus one, since d minus m equals the reciprocal of d and d exceeds one. We can exclude integer dimensions by inequalities in the natural numbers alone.

**Proposition 26.4 · An integer criterion.** A natural number n solves the dimension equation for a natural parameter m if and only if m is zero and n is one.

**Proof.** The equation rules out zero. If n is at most m, multiplication by n makes the square at most mn, impossible. Thus n is at least m plus one. Multiply again by n and compare with the given square to see that n is at most one. These inequalities force both values. Substitution verifies the converse.
-/

theorem fusIntegerTest (m n : Nat) :
    n*n = 1 + m*n ↔ m = 0 ∧ n = 1 := by
  constructor
  · intro h
    by_cases low : n ≤ m
    · have hlow := Nat.mul_le_mul_right n low
      omega
    · have high := Nat.mul_le_mul_right n
        (show m+1 ≤ n by omega)
      rw [Nat.add_mul, Nat.one_mul] at high
      omega
  · rintro ⟨rfl,rfl⟩
    rfl

/-!

**Exercise 26.5 · The boundary of the image.** Characterize the possible outputs (u,v) for one step. Include the case m equal to zero.

**Solution.** The input second entry must be u. Thus v has to contain m times u as a summand. Subtracting that amount gives a valid first entry exactly under the stated inequality. At zero the inequality is automatic and the generator interchanges the two coordinates.
-/

theorem fusStepImage (m u v : Nat) :
    (∃ p, fusStep m p = (u,v)) ↔ m*u ≤ v := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    change (b,a+m*b) = (u,v) at h
    rw [Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    omega
  · intro h
    exact ⟨(v-m*u,u), Prod.ext rfl (Nat.sub_add_cancel h)⟩

/-!
All positive parameters therefore obstruct a strong additive tensor functor to ordinary finite-dimensional complex vector spaces. Such a functor would give a natural dimension by taking the dimension of the image. The argument does not prohibit a fusion category with this table. We will construct one at m equal to one.
-/

/-!
# 27. Growth and the two roots

Specialize to m equal to one. Write b n for the multiplicity of X after n tensor factors X. Its initial values are zero and one. From Chapter 3 it satisfies the Fibonacci recurrence. The multiplicity of I after the next step is b n, so consecutive terms of this sequence describe an entire power.

Let d be the positive root of t squared minus t minus one and let s be the other root. The sequences d to the n and s to the n both satisfy the recurrence, by multiplying their defining equations by the nth power. Subtracting these sequences and dividing by d minus s gives the two initial values. An induction using the recurrence therefore proves that the quotient equals b n. As d exceeds one and s equals the negative reciprocal of d, the ratio of consecutive positive terms tends to d. This identifies the spectral radius by watching a single entry of successive powers.

## An exact check on the growth calculation

Ratios can become very close without agreeing. Record the difference of the two cross products of adjacent terms. We will work with integers to retain its sign.
-/

def fusB (n : Nat) : Int := ((power n).2 : Int)

def fusError (n : Nat) : Int :=
  fusB n * fusB (n+2) - fusB (n+1) * fusB (n+1)

/-!

**Lemma 27.1 · Passing to integers.** The same two-step recurrence holds for the integer sequence.

**Proof.** Apply the inclusion of the natural numbers into the integers to the recurrence of Chapter 3. The inclusion preserves addition.
-/

theorem fusIntRec (n : Nat) :
    fusB (n+2) = fusB n + fusB (n+1) := by
  unfold fusB
  rw [recurrence.2.2 n, Int.natCast_add]

/-!

**Theorem 27.2 · A determinant changes sign.** At each step the new cross-product difference equals the negative of the preceding one.

**Proof.** Let the first three consecutive entries be u, v, w. The new determinant is v times the sum of v and w, minus w squared. Subtract the term vw from w squared to leave w times the difference of w and v, namely wu. The answer is v squared minus wu as required.
-/

theorem fusAlternate (n : Nat) :
    fusError (n+1) = -fusError n := by
  have step := fusIntRec n
  have prod := congrArg (fun a => a * fusB (n+2)) step
  change fusB (n+2) * fusB (n+2) =
    (fusB n + fusB (n+1)) * fusB (n+2) at prod
  rw [Int.add_mul] at prod
  unfold fusError
  rw [fusIntRec (n+1), Int.mul_add, Nat.add_assoc n 1 1]
  rw [show 1+1 = (2 : Nat) from rfl, prod]
  omega

/-!

**Exercise 27.3 · No accidental equality.** Show that the difference is always one or negative one. What does this imply about two consecutive ratios with positive denominators?

**Solution.** The initial difference is negative one, since the middle term is one and the first is zero. Negation exchanges the two possibilities, so induction proves the claim. Equal ratios would give a zero difference after cross multiplication.
-/

theorem fusCassini (n : Nat) :
    fusError n = 1 ∨ fusError n = -1 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [fusAlternate]
    omega

/-!

**Exercise 27.4 · The first eight powers.** Use the recurrence to compute the multiplicity pairs at exponents five through eight and the difference at exponent six.

**Solution.** At exponent four the entries are two and three. Shift the second entry into the first position and add to find the new second entry. This gives (3,5), (5,8), (8,13), (13,21). The cross products at six are eight times twenty-one and thirteen times thirteen.
-/

theorem fusPowerSample :
    power 5 = (3,5) ∧ power 6 = (5,8) ∧
    power 7 = (8,13) ∧ power 8 = (13,21) ∧
    fusError 6 = -1 := by
  decide

/-!
The negative root s also gives a real ring homomorphism by evaluation of polynomials. It takes a negative value on X, so it is excluded by the positivity condition in Chapter 23. We will see both roots again when choosing an associator. It is important to distinguish the uniqueness of a positive dimension from uniqueness of a tensor category with this fusion ring.

# 28. From multiplicity to a basis of paths

For simples x, y and z let V(x,y,z) be the space of maps from z into x tensor y. Choose a basis of each such space. Given a parenthesized product of simples, decorate each internal edge by a simple class and each vertex by one of the chosen basis maps. Compose the maps outward from the root toward the input leaves, tensoring maps at disjoint vertices. The composite embeds the root label into the whole product.

Why are these composites a basis? At a binary vertex with inputs U and W, write each input as a direct sum of its simple copies using the bases already built. Tensor distributes over these sums. For each resulting pair of simple inputs, the chosen vertex basis accounts for all copies of the given output. The projections dual to the inclusions isolate each summand. Thus the composites span and are independent. Induction on the tree proves the assertion, starting at a leaf with the identity map.

For a triple of inputs an associator from left grouping to right grouping induces an invertible map on each space of maps out of a fixed simple. Its matrix in the two path bases is called an F-matrix. Its columns are indexed by the left paths and its rows by the right paths. In the Fibonacci table no individual vertex has multiplicity greater than one. Even so, three X inputs with output X have two paths. The intermediate label can be I or X.

## Enumerating paths before filling a matrix

Use two symbols i and x. A vertex is valid if the desired output occurs in the product. For four X inputs with a fixed output, a fully left-associated path has two internal labels u and v before the root. Combine the first pair into u, then combine u with the third X into v and finally combine v with the fourth X. For a balanced tree u and v label the two pairs instead. The functions below return truth values for these conditions.
-/

inductive FusLabel where
  | i
  | x
  deriving DecidableEq

def fusVertex : FusLabel → FusLabel → FusLabel → Bool
  | .i, b, c => decide (b = c)
  | .x, .i, c => decide (c = FusLabel.x)
  | .x, .x, _ => true

def fusLeftPath (z u v : FusLabel) : Bool :=
  fusVertex .x .x u && fusVertex u .x v && fusVertex v .x z

def fusMiddlePath (z u v : FusLabel) : Bool :=
  fusVertex .x .x u && fusVertex .x .x v && fusVertex u v z

/-!

**Lemma 28.1 · Three leaves.** The channel from three X inputs to the unit requires intermediate label X. For output X either intermediate label works.

**Proof.** Both labels can be produced at the first vertex. Multiplying I by X then gives only X. Multiplying X by X gives both outputs.
-/

theorem fusThreeLeaves (u : FusLabel) :
    (fusVertex u .x .i = true ↔ u = .x) ∧
    fusVertex u .x .x = true := by
  cases u <;> decide

/-!

**Exercise 28.2 · The unit sector.** Describe the pairs of internal labels for four X inputs with output I, both on the fully left-associated tree and on the balanced tree.

**Solution.** In the fully left grouping the last input X forces v to be X, and either first pair is allowed. In the balanced grouping the two labels must coincide by self-duality. Both possible equal pairs occur.
-/

theorem fusUnitPaths (u v : FusLabel) :
    (fusLeftPath .i u v = true ↔ v = .x) ∧
    (fusMiddlePath .i u v = true ↔ u = v) := by
  cases u <;> cases v <;> decide

/-!

**Proposition 28.3 · The three-dimensional sector.** For output X each of the two trees permits exactly the pairs other than (I,I).

**Proof.** The balanced product fails only for the pair of units. In the fully left grouping the forbidden pair would require I multiplied by X to give I. For u equal to X either v works, since the last step to X is allowed from both values of v.
-/

theorem fusThreePaths (u v : FusLabel) :
    (fusLeftPath .x u v = true ↔ u = .x ∨ v = .x) ∧
    (fusMiddlePath .x u v = true ↔ u = .x ∨ v = .x) := by
  cases u <;> cases v <;> decide

/-!

**Exercise 28.4 · Reversing a tree.** Justify reading the same lists on trees reflected across a vertical axis. Identify the local symmetry of the table needed for this argument.

**Solution.** Every reflection exchanges the two inputs at each binary vertex while preserving its output. The vertex test is symmetric in its two inputs. With a unit input the other label is returned, regardless of order. Two X inputs are unchanged. Applying this test at every vertex preserves the set of paths.
-/

theorem fusMirrorVertex (u v z : FusLabel) :
    fusVertex u v z = fusVertex v u z := by
  cases u <;> cases v <;> cases z <;> decide

/-!
Reflection here compares admissible labels. It supplies neither a braiding nor an identification of the actual basis vectors. Even for one-dimensional vertex spaces we can multiply each chosen vector by any nonzero scalar. On a given path this multiplies the composite by the product of the vertex scalars. If left and right bases change by diagonal matrices P and Q respectively, the new F-matrix is the inverse of Q times the old F-matrix times P. This is the source of a useful freedom in writing the next calculation.
-/

/-!
# 29. A matrix for three Fibonacci labels

We will construct a fusion category with the Fibonacci table. Start with pairs of finite-dimensional complex vector spaces, with maps acting separately on the two entries. The two simple objects I and X have a line in one position and zero in the other. The tensor of (U,V) and (W,Z) has first component the sum of U tensor W and V tensor Z. Its second component is the sum of U tensor Z, V tensor W and V tensor Z. On morphisms use the corresponding direct sums of tensor products of linear maps. The one line in the first position is the unit, with the usual scalar identifications.

On a triple expand the two parenthesizations into direct sums of ordinary triple tensor products. For each fixed choice of simple input labels and root label the repeated copies of a triple tensor product are indexed by the paths of Chapter 28. We apply the ordinary reassociation on the vector space factors and a matrix on the path index. This is natural, since the maps on the three input spaces act in the same way on every repeated copy.

## The only two-dimensional block

If any input is I use the canonical identification of paths obtained by removing it. If all three inputs are X and the output is I choose the scalar one. When all inputs and the output are X order both path bases by the intermediate labels I, X. Let a satisfy a squared plus a equals one. Take the matrix M with top row (a,1) and bottom row (a,−a). This is the normalization of the rank two example in Section 2.5 of [Ostrik's paper](https://arxiv.org/abs/math/0203255). We will verify the choice directly.

Think of a column (u,v) as two amplitudes. The resulting column is (au+v, a times the difference of u and v). The code works over integral expressions p plus qa, keeping the two integer coefficients as a pair. Multiplication by a sends this pair to (q,p−q). This calculation is exact for either root. To check a complex matrix equality it suffices to verify its columns over these coefficients, since the same columns are obtained after substitution in the complex numbers.
-/

abbrev FusCoeff := Int × Int

def fusPlus (u v : FusCoeff) : FusCoeff :=
  (u.1+v.1, u.2+v.2)

def fusMinus (u v : FusCoeff) : FusCoeff :=
  (u.1-v.1, u.2-v.2)

def fusA (u : FusCoeff) : FusCoeff := (u.2, u.1-u.2)

def fusM (u v : FusCoeff) : FusCoeff × FusCoeff :=
  (fusPlus (fusA u) v, fusA (fusMinus u v))

/-!

**Lemma 29.1 · Reducing powers.** Multiplying a coefficient twice by a and adding its first multiple recovers the original coefficient.

**Proof.** Starting at (p,q) the first multiple is (q,p−q) and the second is (p−q,2q−p). Addition cancels the unwanted terms in both entries.
-/

theorem fusReduce (u : FusCoeff) :
    fusPlus (fusA (fusA u)) (fusA u) = u := by
  apply Prod.ext <;> simp only [fusPlus, fusA] <;> omega

/-!

**Exercise 29.2 · Two columns.** Compute the images of the two standard basis vectors. Explain the effect on an input path through the unit.

**Solution.** The input with coefficient one in the first position gives a in both positions. A unit intermediate label therefore has a contribution in each new channel. The second input gives one in the first position and negative a in the second.
-/

theorem fusColumns :
    fusM (1,0) (0,0) = ((0,1),(0,1)) ∧
    fusM (0,0) (1,0) = ((1,0),(0,-1)) := by
  decide

/-!

**Theorem 29.3 · The inverse move.** Applying the two-dimensional matrix twice returns the original pair of coefficients.

**Proof.** In the first entry the two terms involving v have opposite signs, leaving the sum of a squared and a times u. In the second entry the two terms involving u cancel, leaving the same factor multiplying v. The quadratic relation sets both factors equal to one.
-/

theorem fusInvolution (u v : FusCoeff) :
    fusM (fusM u v).1 (fusM u v).2 = (u,v) := by
  rcases u with ⟨p,q⟩
  rcases v with ⟨r,s⟩
  simp only [fusM, fusA, fusPlus, fusMinus, Prod.mk.injEq]
  omega

def fusConj (u : FusCoeff) : FusCoeff := (u.1-u.2,-u.2)

/-!

**Exercise 29.4 · Changing the root.** The other root of the quadratic is negative one minus a. Give the corresponding substitution on pairs. Show that it is involutive and interchanges the two possible multiplication operators.

**Solution.** Substitution in p plus qa gives constant coefficient p minus q and new linear coefficient negative q. Applying this operation again restores both coefficients. Substitution after multiplication by a agrees with multiplication by negative one minus a after substitution.
-/

theorem fusOtherRoot (u : FusCoeff) :
    fusConj (fusConj u) = u ∧
    fusConj (fusA u) =
      fusMinus (0,0) (fusPlus (fusConj u) (fusA (fusConj u))) := by
  rcases u with ⟨p,q⟩
  simp only [fusConj, fusMinus, fusA, fusPlus, Prod.mk.injEq]
  omega

/-!
The inverse calculation establishes that the proposed natural transformation is an isomorphism. The triangle holds by the unit normalization. The pentagon is an additional comparison between distinct sequences of isomorphisms. Even a matrix that is its own inverse can fail that comparison.

# 30. The pentagon on four X inputs

Use input positions A, B, C, D, all occupied by X. The short route from the fully left grouping to the fully right grouping passes through the balanced tree with pairs AB and CD. The long route first pairs BC inside the first triple, then moves A past the outside parentheses, then reassociates B, C, D. We will write the two resulting matrices on each output sector.

**Figure 30 · The two matrix products.** Apply each new move on the left. Along the upper route the first step applies D, then the swap of coordinates P and another D. The lower route ends by applying B to D B.

For unit output the fully left and fully right paths are indexed by the first pair AB and last pair CD respectively. Each can be I or X. Along the short route the balanced tree forces these two labels to coincide. Each step has either a unit input or a unit output and scalar one. Along the long route the first triple has output X, so the first move is M. The middle move has output I and leaves the label of BC unchanged. The last triple again has output X. Thus the two routes act by the identity and by M squared, which agree by Chapter 29.

## Keeping track of the three positions

For output X use the list (I,X), (X,I), (X,X) in that order. An end tree records first the pair label and then the triple label. On the balanced tree record the AB and CD labels in that order. On the two interior trees of the long route record the BC label first and the enclosing triple label second. These conventions specify which coordinate must be held fixed at every step.

Let D act by leaving position one alone and applying M to positions two and three. Let B act by leaving position two alone and applying M to positions one and three. The letters D and B now denote matrices. Let P interchange the first two positions, which reverses the order of the two labels in each pair.

On the short route the first move holds AB fixed, so acts by D. To hold CD fixed on the next move, reverse the order of the balanced labels by P, then act by D. On the long route the first move holds the first triple output fixed, hence acts by B. The middle move holds BC fixed and acts by D. The last holds the final triple output fixed and acts by B. This gives the matrix equation D P D = B D B.
-/

abbrev FusState := FusCoeff × FusCoeff × FusCoeff

def fusD (s : FusState) : FusState :=
  (s.1, fusM s.2.1 s.2.2)

def fusP (s : FusState) : FusState :=
  (s.2.1,s.1,s.2.2)

def fusBlockB (s : FusState) : FusState :=
  let t := fusM s.1 s.2.2
  (t.1,s.2.1,t.2)

/-!

**Exercise 30.1 · The second block.** Express B using only D and P. Identify the position untouched by the composite.

**Solution.** Interchange the first two positions before using D. The old second position now lies in its fixed slot. Interchange again after the matrix acts, restoring the old second position and returning the other two outputs in order.
-/

theorem fusConjugateBlock (s : FusState) :
    fusBlockB s = fusP (fusD (fusP s)) := by
  rfl

/-!

**Lemma 30.2 · The balanced route.** Starting at (x,y,z), the short route gives entries ay plus z, then ax plus a times the difference y minus z, then a times the difference of x and a times that same difference.

**Proof.** After D the entries are x and the two components of M acting on (y,z). Now P puts the first of those components in the fixed slot. On the two remaining entries D applies M to x and the second component. Substituting the formula for M yields the three expressions.
-/

theorem fusBalanced (x y z : FusCoeff) :
    fusD (fusP (fusD (x,y,z))) =
      (fusPlus (fusA y) z,
       fusPlus (fusA x) (fusA (fusMinus y z)),
       fusA (fusMinus x (fusA (fusMinus y z)))) := by
  rfl

/-!

**Theorem 30.3 · The three-channel pentagon.** The composite B D B agrees with D P D on every triple of coefficients.

**Proof.** After the first B and D the entries are ax plus z, ay plus a times the difference x minus z, and a times y minus a squared times the difference x minus z. Applying the last B leaves the middle expression unchanged. In the new first entry the terms in x cancel, leaving ay plus the sum of a and a squared times z. In the last entry the coefficients of x, y, z are respectively a squared plus a cubed, negative a squared, and a minus a cubed. The relation a squared plus a equals one reduces these to a, negative a squared, and a squared. Comparison with the balanced route gives equality in all three positions.
-/

theorem fusPentagon (s : FusState) :
    fusBlockB (fusD (fusBlockB s)) =
      fusD (fusP (fusD s)) := by
  rcases s with ⟨⟨p,q⟩,⟨r,t⟩,⟨u,v⟩⟩
  simp only [fusBlockB, fusD, fusP, fusM, fusPlus, fusA,
    fusMinus, Prod.mk.injEq]
  omega

/-!

**Counterexample 30.4 · Identity matrices on every triple.** Replacing M by the identity in this path convention breaks the three-channel equation.

**Proof.** Both block matrices become the identity. The short route retains P because of the order of the balanced labels. The long route fixes every vector. On the first basis vector P puts the nonzero entry in the second position.
-/

theorem fusWrongMove :
    ∃ s : FusState, fusP s ≠ s := by
  exact ⟨((1,0),(0,0),(0,0)), by decide⟩

/-!
For any four simple inputs with a unit among them, erase one occurrence of the unit. Each move involving it as a single input becomes a canonical identification. On each route the surviving reassociation is the same map of the remaining three factors. For instance with B a unit the short route reassociates A, C, D and then removes a trivial move. The long route makes a trivial move first and last, with that same reassociation in the middle. The identical argument works at the other three positions, or one can erase further units until at most two nonunit labels remain. Finally expand arbitrary objects by their multiplicity spaces. Both routes act by the same ordinary rebracketing on vector factors and the matrices just checked on path indices. This completes the pentagon for the proposed tensor product.
-/

/-!
# 31. Rigidity and the realization question

A solution of the pentagon has given us a monoidal category. To obtain a fusion category we must still supply duals. Let the dual of X be X. Take as cup the inclusion of I in X tensor X and as cap the projection onto the same summand multiplied by a scalar c. The inclusion and projection refer to the specific coordinates of Chapter 29.

In the composite starting with the cup on the left, we enter the three-input space with output X at its first basis vector. Reassociation applies M. Projecting the right pair to I selects the first coordinate, which is a, then multiplies it by c. The opposite composite uses the inverse matrix in the same position. Since M is involutive it gives exactly the same scalar. Both triangles reduce to ca = 1. We may therefore take c equal to one plus a.

## Checking the two bends on coefficients

On the quadratic coefficients write multiplication by one plus a as the sum of the identity and multiplication by a. The code tracks an arbitrary amplitude u, so it checks the entire one-dimensional channel at each bend.
-/

def fusCap (u : FusCoeff) : FusCoeff := fusPlus u (fusA u)

/-!

**Proposition 31.1 · The two snake calculations.** Including the unit channel, applying M and scaling the projected channel by one plus a returns every input. Scaling the input before the move gives the same result.

**Proof.** The selected entry of the first column multiplies by a. Multiplication by one plus a on either side then gives the sum of the first and second multiples by a. That sum equals the input by the quadratic relation. For the inverse direction the same matrix represents the reverse move.
-/

theorem fusBends (u : FusCoeff) :
    fusCap (fusM u (0,0)).1 = u ∧
    (fusM (fusCap u) (0,0)).1 = u := by
  rcases u with ⟨p,q⟩
  simp only [fusCap, fusM, fusA, fusPlus, Prod.mk.injEq]
  omega

/-!

**Exercise 31.2 · The closed loop.** Compute the value of a cup followed immediately by the normalized cap. Show why the unscaled projection would fail the preceding straightening test.

**Solution.** Closing the loop simply pairs the unit inclusion with its projection, leaving the normalization scalar one plus a. In the bend with no scaling the first column contributes a. In pair coordinates these outputs are (1,1) and (0,1) on input (1,0). The second differs from the identity value.
-/

theorem fusLoopValue :
    fusCap (1,0) = (1,1) ∧
    (fusM (1,0) (0,0)).1 ≠ (1,0) := by
  decide

/-!
The unit is self-dual with its usual structural maps. For a finite sum of dualizable objects take the sum of their duals, sum the cups into matching summands and define the cap to be zero on unmatched summands. In each straightening composite the input summand kills all terms except the matching one, where the simple identity applies. This supplies duals for every object. The pair category is abelian and semisimple, with two simple classes and finite-dimensional Hom spaces. Its tensor product is bilinear and exact by the split sequences. We have thus realized the Fibonacci ring over the complex numbers for either choice of a.

In particular a fusion category can lack a fiber functor to vector spaces. The obstruction concerns a strong linear tensor functor, whose induced dimension was excluded in Chapter 26. It does not forbid our use of ordinary vector spaces to describe the two multiplicity spaces of each object.

## The much stronger obstruction for large m

The classification theorem of [Viktor Ostrik](https://arxiv.org/abs/math/0203255) gives exactly four tensor equivalence classes of complex fusion categories of rank two. Two have m equal to zero and two have m equal to one. It is instructive to isolate the numerical end of the argument that excludes m at least two. We use as external inputs the modular structure established there for positive m, the finite order of the twist and the modular Gauss sum identity. The following computation explains why those inputs suffice.

Write d for the ribbon dimension of X, which may be negative, and t for its twist. The identity says that the product of one plus t times d squared and one plus the inverse of t times d squared equals one plus d squared. Expand, cancel the ones and divide by d squared. The equation d squared equals one plus md rules out zero. The sum of t and its inverse equals one minus d squared. Its absolute value is therefore the absolute value of md and is at most two.

For m at least two the discriminant m squared plus four lies between consecutive squares. Hence the two possible values of d are conjugate over the rationals. We can choose an embedding of the number field generated by d and t into the complex numbers that sends d to the positive root. Indeed start on the quadratic field and extend the embedding by a complex root of the transported minimal polynomial of t. The image of t remains a root of unity. Consequently the same absolute value bound applies to the positive root. That root exceeds m, making the absolute value exceed m squared. This is impossible.

**Lemma 31.3 · The discriminant gap.** For every natural m at least two, m squared plus four lies strictly between the squares of m and m plus one.

**Proof.** The lower gap is four. The upper gap equals twice m minus three, positive throughout the specified range. Expand the upper square to apply this linear comparison.
-/

theorem fusSquareGap (m : Nat) (h : 2 ≤ m) :
    m*m < m*m + 4 ∧ m*m + 4 < (m+1)*(m+1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-!

**Exercise 31.4 · The last inequality.** Complete the integer part of the obstruction by proving that no natural parameter at least two can have square strictly less than two. Identify which preceding assumptions are absent from this arithmetic statement.

**Solution.** Multiply the lower bound two by itself and use monotonicity in both factors. This forces the square to be at least four. Neither modularity nor the Gauss sum formula enters this calculation. Both were needed to produce the bound it contradicts.
-/

theorem fusFinalBound (m : Nat) (h : 2 ≤ m) :
    ¬ m*m < 2 := by
  have lower := Nat.mul_le_mul h h
  omega

/-!
This separation of the classification argument matters. The associative tables of Chapter 26 exist for every m. The integer dimension test fails already at one. The next obstruction eliminates even complex fusion categories once m reaches two. Its proof uses more categorical information than the bare table, whereas the construction at one required specific choices of maps satisfying coherence.
-/

/-!
# 32. A basis indexed by a group

Suppose a fusion experiment has exactly two outcomes, denoted 0 and 1. Fusing two copies of 1 always gives 0. No multiplicity space has dimension greater than one when we fuse two simples. How much freedom can possibly remain? By the time we have solved the two hexagons we will have found four distinct braided theories over the complex numbers. Each has the same fusion table. Two even have the same double crossings.

## The summands of a convolution

Return to the pointed category of Chapter 24. For a finite group G with identity e, write Vec(G) for the category of finite dimensional complex G-graded spaces and L(g) for its simple line concentrated in degree g. The tensor unit is L(e). The degree t component of V ⊗ W is the direct sum of V(g) ⊗ W(h) over ordered pairs with gh = t. This operation is called convolution. We normally identify the product L(g) ⊗ L(h) with L(gh) by multiplying standard basis vectors. A change in these identifications will play an important role in Chapter 34.

Consider a triple product with factors U,V,W. On the left grouping, first combine U(g) and V(h), then use the inverse of gh to find the degree in W needed to reach t. On the right grouping, use the inverse of g to find the total degree required from the pair V,W. Once we select V(h), use the inverse of h to recover the remaining degree. Does this place the same vector space in the third slot? For a nonabelian group the order of taking inverses matters.

In the following interface op means group multiplication. The letter e denotes the identity. The calculation applies also to infinite groups if we require the spaces to have finite support.
-/

structure BrdGroup (G : Type) where
  op : G → G → G
  e : G
  inv : G → G
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  left : ∀ x, op e x = x
  right : ∀ x, op x e = x
  cancelL : ∀ x, op (inv x) x = e
  cancelR : ∀ x, op x (inv x) = e

/-!

**Lemma 32.1 · Matching the third summand.** Removing the prefix gh from a target degree t in one step gives the same remaining degree as removing g first and then h.

**Proof.** Call the degree obtained in two steps k. In the product (gh)k, reassociate so that h meets its own inverse first. Cancel it and then cancel the adjacent copies of g and its inverse. The result is t. Applying the inverse of gh on the left recovers k, giving the claimed equality. Thus the two descriptions index the same triple summands, even before we choose an isomorphism on each.
-/

theorem brdMissing {G : Type} (m : BrdGroup G) (g h t : G) :
    m.op (m.inv (m.op g h)) t =
      m.op (m.inv h) (m.op (m.inv g) t) := by
  let k := m.op (m.inv h) (m.op (m.inv g) t)
  have p : m.op (m.op g h) k = t := by
    unfold k
    rw [m.assoc g h, ← m.assoc h, m.cancelR, m.left,
      ← m.assoc, m.cancelR, m.left]
  calc
    _ = m.op (m.inv (m.op g h)) (m.op (m.op g h) k) := by
      rw [p]
    _ = k := by rw [← m.assoc, m.cancelL, m.left]

/-!
When the grading group is the two element group, write its operation as addition modulo two. In code we use false for degree zero and true for degree one. A multiplicity pair (a,b) records the dimensions in this order. Tensoring two such objects contributes the even-even and odd-odd pairs to degree zero. Both mixed pairs contribute to degree one. Compare the rule of Chapter 3, where an odd-odd pair would also have contributed to the second coordinate.
-/

def brdConv (p q : Nat × Nat) : Nat × Nat :=
  (p.1*q.1 + p.2*q.2, p.1*q.2 + p.2*q.1)

/-!

**Proposition 32.2 · A dimension that survives forgetting.** The sum of the two coordinates after convolution equals the product of the two input sums.

**Proof.** Distribute the product of sums. All four ordered contributions occur exactly once, with the two same-parity contributions grouped together on the convolution side. Associativity and commutativity of addition put them in the same order.
-/

theorem brdTotal (p q : Nat × Nat) :
    (brdConv p q).1 + (brdConv p q).2 =
      (p.1 + p.2) * (q.1 + q.2) := by
  simp only [brdConv, Nat.add_mul, Nat.mul_add]
  ac_rfl

/-!

**Exercise 32.3 · Forgetful cancellation.** Can the multiplicity pair (1,1) distinguish the two simple lines by tensoring? Describe its entire fiber relation on pairs.

**Solution.** Each coordinate after multiplication is the sum of the two old coordinates. Equality of these sums is sufficient and can also be read back from just the first coordinate. In particular (1,0) and (0,1) have equal images. Direct sums of invertible objects can lose information.
-/

theorem brdRegular (p q : Nat × Nat) :
    brdConv (1,1) p = brdConv (1,1) q ↔
      p.1 + p.2 = q.1 + q.2 := by
  simp [brdConv, Nat.add_comm]

/-!

**Exercise 32.4 · An inverse before decategorification.** Show on multiplicities that tensoring twice by the odd line fixes every object. Give the corresponding isomorphism on spaces.

**Solution.** Each tensoring swaps the components. On spaces reassociate the two copies of the line together, send their two basis vectors tensored together to the scalar one, then use the unit isomorphism. These maps commute with every degree-preserving map. The checked part records the effect on the two dimensions.
-/

theorem brdShift (p : Nat × Nat) :
    brdConv (0,1) (brdConv (0,1) p) = p := by
  simp [brdConv]

/-!
# 33. Reading a scalar from the pentagon

Choose the map between the two associations of three simple lines. After identifying both lines with L(ghk), a map is just multiplication by a complex number. Invertibility requires that number to be nonzero. Denote it by ω(g,h,k), reading the associator from (gh)k to g(hk). We fix the ordinary unitors and impose normalization, meaning that ω is one if any input is e.

This choice prescribes an associator on all objects. On the summand of degrees g,h,k use the ordinary vector space reassociation multiplied by ω(g,h,k). Naturality follows because the maps in each variable preserve the three degrees. For uniqueness, take any three homogeneous vectors and view them as images of the standard vectors under three maps out of simple lines. Naturality forces precisely the indicated value on their pure tensor. Such tensors span.

## Which products must agree?

Write four successive degrees g,h,k,l. The short route first rotates the triple gh,k,l, then the triple g,h,kl. Its scalar is ω(gh,k,l) ω(g,h,kl). The long route gives ω(g,h,k) ω(g,hk,l) ω(h,k,l). Once the degrees are fixed, the ordinary vector space maps on the two paths agree on every pure tensor. Equality of the two products is therefore sufficient. Testing on lines proves necessity. This equation is the group 3-cocycle condition with trivial action on the coefficients. Normalization gives the triangle. Write Vec(G,ω) for the resulting monoidal category.

For additive calculations, replace a multiplicative scalar by its exponent. We first use integral exponents of the positive real number two, so there is no ambiguity modulo a period. This tests identities involving addition and subtraction, including the gauge calculation in Chapter 34. Finite-order phases enter separately in Chapter 35. The functions below return the two path exponents.
-/

abbrev BrdTriple (G : Type) := G → G → G → Int

def brdShort {G : Type} (m : BrdGroup G) (w : BrdTriple G)
    (g h k l : G) : Int :=
  w (m.op g h) k l + w g h (m.op k l)

def brdLong {G : Type} (m : BrdGroup G) (w : BrdTriple G)
    (g h k l : G) : Int :=
  w g h k + w g (m.op h k) l + w h k l

def BrdCocycle {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) : Prop :=
  ∀ g h k l, brdShort m w g h k l = brdLong m w g h k l

def BrdNormal {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) : Prop :=
  ∀ g h, w m.e g h = 0 ∧ w g m.e h = 0 ∧ w g h m.e = 0

/-!

**Lemma 33.1 · Superposing solutions.** For integral exponents, the pointwise sum of two solutions of the pentagon is again a solution.

**Proof.** Expand both paths for the sum. Collect all terms from the first function together and then all terms from the second. The difference of the paths splits as a sum of two differences, both zero. The same argument multiplies scalar solutions for any abelian coefficient group.
-/

theorem brdSuperpose {G : Type} (m : BrdGroup G)
    (v w : BrdTriple G) (hv : BrdCocycle m v)
    (hw : BrdCocycle m w) :
    BrdCocycle m (fun a b c => v a b c + w a b c) := by
  intro a b c d
  have j := hv a b c d
  have k := hw a b c d
  simp only [brdShort, brdLong] at j k ⊢
  omega

/-!

**Proposition 33.2 · One inverse value determines the other.** For a normalized integral solution the values at (g, inverse g, g) and (inverse g, g, inverse g) sum to zero.

**Proof.** Insert the alternating quadruple starting with g. Every adjacent product is the identity. Both short terms and the middle long term vanish, leaving the asserted sum on the long path. In multiplicative language the two surviving scalars are reciprocal. Remember this substitution when we return to cups.
-/

theorem brdOpposite {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) (hw : BrdCocycle m w)
    (n : BrdNormal m w) (g : G) :
    w g (m.inv g) g + w (m.inv g) g (m.inv g) = 0 := by
  have h := hw g (m.inv g) g (m.inv g)
  rw [brdShort, brdLong, m.cancelR, m.cancelL,
    (n g (m.inv g)).1, (n g (m.inv g)).2.2,
    (n g (m.inv g)).2.1] at h
  omega

/-!

**Exercise 33.3 · A constant rescaling.** A proposed exponent is the same integer s on every triple. Prove directly from the pentagon alone that s is zero.

**Solution.** Use four copies of e. The two exponents are twice s and three times s. Cancellation gives s = 0. In scalar notation a constant nonzero λ would have to satisfy λ squared equals λ cubed. The equation excludes even a simultaneous change on all the unit summands.
-/

theorem brdConstant {G : Type} (m : BrdGroup G)
    (s : Int) (h : BrdCocycle m (fun _ _ _ => s)) :
    s = 0 := by
  have j := h m.e m.e m.e m.e
  simp only [brdShort, brdLong] at j
  omega

/-!

**Exercise 33.4 · A shortcut for checking normalization.** Suppose the pentagon holds over integral exponents and every triple with e in the middle has value zero. Deduce both remaining normalization laws.

**Solution.** Use the quadruple (e,e,g,h). A single copy of the desired first-slot value appears on the short path, two copies on the long one. The other terms vanish. Now use (g,h,e,e), which isolates the last-slot value with the same multiplicities. This explains the strength of the triangle once the pentagon is available.
-/

theorem brdNormalize {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) (hw : BrdCocycle m w)
    (mid : ∀ a b, w a m.e b = 0) : BrdNormal m w := by
  intro g h
  have j := hw m.e m.e g h
  have k := hw g h m.e m.e
  simp only [brdShort, brdLong, m.left, m.right, mid] at j k
  exact ⟨by omega, mid g h, by omega⟩

/-!
# 34. Changing the chosen multiplication maps

Two observers can choose different identifications of L(g) ⊗ L(h) with L(gh). A table of associator entries depends on those choices. We need an equivalence test that accounts for them.

Take an identity-on-objects linear functor from Vec(G,ω) to Vec(G,η). Choose a tensorator J in the direction F(g) ⊗ F(h) to F(gh). On the two lines let its scalar be j(g,h). Use the identity at the unit and require j(e,g) = j(g,e) = 1. Start with the three image lines associated to the left and finish inside F at the right association. Multiplying on the left first gives j(g,h) j(gh,k) ω(g,h,k). Reassociating in the target first gives η(g,h,k) j(h,k) j(g,hk).

Consequently the source scalar divided by the target scalar must equal the product j(h,k) j(g,hk) divided by j(gh,k) j(g,h). Denote this ratio by δj. The calculation also proves sufficiency, since the proposed tensorator extends by linearity on all homogeneous summands, and its inverse scalars give the inverse equivalence. For an additive exponent u of j we get a signed sum.
-/

def brdDelta {G : Type} (m : BrdGroup G) (u : G → G → Int)
    (g h k : G) : Int :=
  u h k + u g (m.op h k) - u (m.op g h) k - u g h

/-!

**Theorem 34.1 · A boundary passes the pentagon.** For any assignment u of integral exponents to pairs, δu satisfies the additive 3-cocycle equation.

**Proof.** Expand the two paths. The long path cancels its intermediate values on (h,k), (g,hk) and (hk,l). The short path cancels the pair (gh,kl). Match the surviving arguments by associating ghk and hkl consistently. Every survivor on one side now occurs on the other with the same sign. This cancellation proves the multiplicative statement too.
-/

theorem brdBoundary {G : Type} (m : BrdGroup G)
    (u : G → G → Int) : BrdCocycle m (brdDelta m u) := by
  intro g h k l
  simp only [brdShort, brdLong, brdDelta, m.assoc]
  omega

/-!

**Lemma 34.2 · Keeping the unit fixed.** If u vanishes on every pair containing e, then δu satisfies all three normalization conditions.

**Proof.** For the first slot the two remaining terms are u(g,h) and its negative. For the middle slot the left and right unit laws make the two composite arguments ordinary g and h. For the last slot the terms involving h times e and h cancel. All three checks use precisely the vanishing on unit pairs.
-/

theorem brdUnitGauge {G : Type} (m : BrdGroup G)
    (u : G → G → Int) (l : ∀ g, u m.e g = 0)
    (r : ∀ g, u g m.e = 0) :
    BrdNormal m (brdDelta m u) := by
  intro g h
  simp [brdDelta, m.left, m.right, l, r]

/-!
## Two levels of choices

The normalized 3-cocycles form a group under pointwise product, and the boundaries of normalized pair assignments form a subgroup. The quotient is the third group cohomology H³(G, complex units), with trivial coefficient action, in normalized cochains. It classifies the above associators with fixed labeling up to these tensorators. If relabeling is allowed, one further divides by group automorphisms. Indeed an equivalence permutes the simples and preserves their product and unit. Once that permutation is removed, choose isomorphisms on each simple. They extend to a natural isomorphism with the identity on the underlying linear category by the evaluation decomposition of each object into simples with its multiplicity spaces. This transports the tensorator to one of the form just studied. The unit isomorphism can be absorbed in the choice on L(e).

A natural transformation between two identity functors has a scalar on each simple. Replacing the chosen basis vector on L(g) by a multiple with exponent v(g) therefore affects pair exponents by a term of the form v(g) + v(h) − v(gh), up to reversing the direction of comparison.
-/

def brdLineChange {G : Type} (m : BrdGroup G) (v : G → Int)
    (g h : G) : Int :=
  v g + v h - v (m.op g h)

/-!

**Exercise 34.3 · A change invisible on triples.** Compute the boundary of this pair assignment for any integral v, without requiring v(e) = 0.

**Solution.** Each expansion contains one contribution from each of g, h and k. They disappear in the difference. The two intermediate products gh and hk disappear as well. The only potential discrepancy is the argument of v on the product of all three factors, and associativity removes it.
-/

theorem brdSecondDelta {G : Type} (m : BrdGroup G)
    (v : G → Int) (g h k : G) :
    brdDelta m (brdLineChange m v) g h k = 0 := by
  simp only [brdDelta, brdLineChange, m.assoc]
  omega

/-!

**Exercise 34.4 · Composing tensorators.** Given integral tables a, b and c with differences a − b and b − c equal to the boundaries of u and v respectively, produce the gauge carrying a to c.

**Solution.** On each pair compose the two scalar maps, so their exponents add. Boundary is additive because each of its four evaluations distributes over the sum. The two copies of the intermediate table b cancel. When the original assignments are normalized the sum is normalized as well.
-/

theorem brdCompose {G : Type} (m : BrdGroup G)
    (a b c : BrdTriple G) (u v : G → G → Int)
    (h : ∀ x y z, a x y z - b x y z = brdDelta m u x y z)
    (k : ∀ x y z, b x y z - c x y z = brdDelta m v x y z)
    (x y z : G) :
    a x y z - c x y z =
      brdDelta m (fun i j => u i j + v i j) x y z := by
  have p := h x y z
  have q := k x y z
  simp only [brdDelta] at p q ⊢
  omega

/-!
# 35. Two associators on two lines

Return to the two element group. Label the odd degree by 1 and write addition for the group law. Of the eight possible triples, normalization settles seven. Set ω(1,1,1) = λ. What does the pentagon require of λ?

If any input degree is zero, the pentagon holds for every normalized table on this group. For instance, if h is zero, the short path contributes ω(g,k,l) and the middle step on the long path contributes that same factor. All other factors are one. Putting zero in each of the other positions produces the same cancellation. With four odd inputs the short path has scalar one. The long path contributes λ twice. Thus λ squared is one, and both signs occur over the complex numbers.

## Exact phases

The next calculations will also involve square roots of negative one. Record a fourth root of unity by the exponent of i, the imaginary unit, modulo four. In this notation 0 means the scalar one, 1 means i, 2 means negative one and 3 means negative i. The degree 1 of the odd line will be written true in code so that it is distinct from the exponent 1 of i. The operation written with two carets in the listings is exclusive or, hence addition of degrees. A parameter t specifies the only possibly nonzero exponent.
-/

def brdW (t : Fin 4) (x y z : Bool) : Fin 4 :=
  if x && y && z then t else 0

def BrdPent (t : Fin 4) : Prop :=
  ∀ x y z w : Bool,
    brdW t (x ^^ y) z w + brdW t x y (z ^^ w) =
    brdW t x y z + brdW t x (y ^^ z) w + brdW t y z w

/-!

**Proposition 35.1 · The sign test.** For a table of fourth roots as above, the pentagon is equivalent to twice the distinguished exponent being zero modulo four.

**Proof.** On the quadruple of odd degrees all terms containing a sum of adjacent degrees vanish. This leaves exactly the asserted equation. On a quadruple containing zero, discarding the zero input leaves identical contributions on both paths, as in the preceding calculation. The finite proof checks the quadruples for each of the four possible exponents.
-/

theorem brdSignTest : ∀ t : Fin 4,
    BrdPent t ↔ t + t = 0 := by
  unfold BrdPent
  decide

/-!

**Corollary 35.2 · The complete list.** Exactly the exponents 0 and 2 pass the pentagon.

**Proof.** Doubling the four successive residues gives 0, 2, 0 and 2. Combine this list with the sign test. Since every complex solution of the original equation has square one, the use of fourth roots has missed no associator on this group.
-/

theorem brdPentList (t : Fin 4) :
    BrdPent t ↔ t = 0 ∨ t = 2 := by
  rw [brdSignTest]
  omega

/-!
## Could the sign be a basis choice?

For a normalized tensorator, evaluate δj at three odd inputs. Its numerator is j(1,1) j(1,0) and its denominator is j(0,1) j(1,1). The ratio is one regardless of the nonzero complex number chosen at (1,1). Every automorphism of this group fixes the odd degree. By Chapter 34 there are precisely two monoidal equivalence classes with these fusion rules. In the code we test an even stronger allowance on the two unit entries, requiring only that they agree.
-/

def brdChange (j : Bool → Bool → Fin 4)
    (x y z : Bool) : Fin 4 :=
  j y z + j x (y ^^ z) - j (x ^^ y) z - j x y

/-!

**Exercise 35.3 · A unit constraint left free.** For a phase assignment j with j(1,0) = j(0,1), show that the gauge correction vanishes on three odd inputs.

**Solution.** Substitute the two equal unit entries into the signed sum. The value at (1,1) occurs positively and negatively and so does the common unit entry. This computation explains why changing the scalar of the unit comparison cannot remove the sign.
-/

theorem brdGaugeOdd (j : Bool → Bool → Fin 4)
    (h : j true false = j false true) :
    brdChange j true true true = 0 := by
  change j true true + j true false - j false true -
    j true true = 0
  rw [h]
  omega

/-!

**Exercise 35.4 · Detecting normalization indirectly.** Even without any unit requirement on j, show that its boundary cannot equal the twisted table with exponent 2 on all triples.

**Solution.** First use the triple (1,0,1). The two identical terms involving j(1,1) cancel and the prescribed boundary is zero, forcing equality of the two unit entries. The preceding exercise now gives zero at the odd triple, contradicting the prescribed value 2. The same two evaluations work with arbitrary complex units using division.
-/

theorem brdNoGauge :
    ¬ ∃ j : Bool → Bool → Fin 4,
      ∀ x y z, brdChange j x y z = brdW 2 x y z := by
  rintro ⟨j, h⟩
  have u := h true false true
  change j false true + j true true - j true true -
    j true false = 0 at u
  have v := brdGaugeOdd j (by omega)
  rw [h] at v
  exact (by decide : brdW 2 true true true ≠ 0) v

/-!
# 36. Cups and the fiber functor obstruction

Twisting associativity has changed no vector space or tensor product of two objects. To locate the change, compute something using three strands. Put the dual of L(g) in degree h, the inverse of g. Choose a cup into L(g) ⊗ L(h) of scalar b and a cap from L(h) ⊗ L(g) of scalar d. The first straightening goes through the forward associator on (g,h,g). The second uses the backward associator on (h,g,h). Their respective scalars are b ω(g,h,g) d and b d divided by ω(h,g,h).

The alternating quadruple of Chapter 33 gives ω(g,h,g) ω(h,g,h) = 1. A single choice d = 1 and b equal to the inverse of ω(g,h,g) straightens both strands. For the other dual convention apply the same construction starting with h. Sums of the simple cups and caps with the ordinary dual bases now give both duals of every graded object. The twisted categories are fusion categories.

To test a proposed cup and cap for the odd line, write t for the exponent of the associator, u for that of the cup and v for that of the cap. A successful choice must give zero total exponent in both directions.
-/

def BrdSnake (t u v : Fin 4) : Prop :=
  u + t + v = 0 ∧ u + v - t = 0

/-!

**Lemma 36.1 · Solving both triangles.** The two straightening equations hold exactly when twice t vanishes and u + v = t.

**Proof.** The second equation gives u + v = t. Substitute this into the first, commuting the middle summand past v, to obtain t + t = 0. Each step reverses. This small calculation uses that the odd degree is its own inverse.
-/

theorem brdSnakeRule (t u v : Fin 4) :
    BrdSnake t u v ↔ t + t = 0 ∧ u + v = t := by
  unfold BrdSnake
  omega

/-!

**Proposition 36.2 · A corrected cup.** For every phase table satisfying the pentagon, fixing cap exponent zero allows exactly the cup exponent t.

**Proof.** The pentagon already gives the doubled equation. With the cap fixed, the remaining condition is u + 0 = t. For the twisted table the cup must therefore acquire a minus sign. Keeping the familiar untwisted cup would give negative identity on the odd line.
-/

theorem brdCup (t : Fin 4) (h : BrdPent t) (u : Fin 4) :
    BrdSnake t u 0 ↔ u = t := by
  rw [brdSnakeRule]
  have e := (brdSignTest t).mp h
  omega

/-!

**Exercise 36.3 · Rescaling a dual basis.** Add an arbitrary exponent a to the cup and subtract it from the cap. Show that the pair passes exactly the same tests as before.

**Solution.** Their sum is unchanged. The doubled associator condition is independent of either choice. Apply the equivalence of Lemma 36.1 twice. In scalar language one rescales evaluation by the inverse of the factor applied to coevaluation.
-/

theorem brdRescale (t u v a : Fin 4) :
    BrdSnake t (u+a) (v-a) ↔ BrdSnake t u v := by
  rw [brdSnakeRule, brdSnakeRule]
  omega

/-!
## Forgetting more than the grading

A fiber functor here means a faithful exact complex-linear strong monoidal functor to finite dimensional complex vector spaces. The ordinary direct sum over all degrees is faithful, exact and linear on either of our categories. On the untwisted one it has an evident tensorator, obtained by distributing the tensor product over the summands. Could a different tensorator work for the twisted one?

In fact no fiber functor exists for the twisted category. A strong monoidal functor sends each invertible object to an invertible vector space. Its dimension is a positive integer with a multiplicative inverse among integers, so it is one. Choose a basis on each image line, taking the unit vector prescribed by the unit comparison. The tensorator on pairs becomes a normalized nonzero scalar j. Its coherence equation is precisely ω = δj because the target vector spaces have ordinary reassociation. Evaluating at (1,1,1) contradicts the negative sign. This argument also rules out a complex-linear strong monoidal functor even if faithfulness and exactness were dropped.

The obstruction has a useful converse for any finite group G. If ω is a normalized boundary δj, the same scalars j define a tensorator on the direct sum functor. Naturality and coherence hold summand by summand. We have therefore proved that Vec(G,ω) admits a fiber functor exactly when the class of ω is trivial. Compare Chapter 5. There a dimension failed to exist. Here all simple dimensions are one, and the failure occurs one level later.
-/

def BrdForget (t : Fin 4) : Prop :=
  ∃ j : Bool → Bool → Fin 4,
    ∀ x y z, brdChange j x y z = brdW t x y z

/-!

**Exercise 36.4 · The phase version of the obstruction.** Determine exactly when the coherence equation with fourth-root tensorators has any solution, even allowing unnormalized pair assignments.

**Solution.** As in Exercise 35.4, the middle-unit triple forces equality of the unit entries. The correction on three odd inputs is now zero, so the distinguished exponent must be zero. Conversely the zero pair assignment has zero boundary everywhere.
-/

theorem brdForgetCriterion (t : Fin 4) :
    BrdForget t ↔ t = 0 := by
  constructor
  · rintro ⟨j, h⟩
    have u := h true false true
    change j false true + j true true - j true true -
      j true false = 0 at u
    exact (h true true true).symm.trans (brdGaugeOdd j (by omega))
  · rintro rfl
    exact ⟨fun _ _ => 0, by decide⟩

/-!
# 37. Two hexagons

A braiding is a natural family of isomorphisms c(X,Y) from X ⊗ Y to Y ⊗ X compatible with tensoring in each variable. The compatibility asks that moving one strand over a bundle agree with moving it over each constituent. There are two such tests, according to which side carries the bundle. The inverse of c(X,Y) undoes a crossing. The map c(Y,X) introduces a second crossing. We keep them distinct.

In Vec(G,ω) the source and target on a pair of lines have degrees gh and hg. A nonzero map forces equality, so a braiding requires G abelian. Use additive notation from now on. On each pair x,y, write r(x,y) for the scalar multiplying the ordinary flip. By naturality on vectors all components are forced. The maps with the unit are the usual identifications, so r is normalized.

## Following the parentheses

Begin at x(yz) and end at (yz)x. A single crossing gives r(x,y+z). To use two crossings, first apply the inverse associator on x,y,z. Exchange x and y, reassociate forward on y,x,z, exchange x and z, and finish by reassociating backward on y,z,x. The resulting product is r(x,y) r(x,z) ω(y,x,z) divided by ω(x,y,z) ω(y,z,x).

Now begin at (xy)z and end at z(xy). A single crossing gives r(x+y,z). Reassociate forward on x,y,z, exchange y and z, reassociate backward on x,z,y, exchange x and z, then reassociate forward on z,x,y. This product is r(y,z) r(x,z) ω(x,y,z) ω(z,x,y) divided by ω(x,z,y). Equate each single crossing to its five-step route. Each polygon has six edges, hence the hexagon terminology.

First isolate the formal cancellation common to all scalar solutions. For the next three results we use arbitrary integral exponents on an abelian group, writing m.op for the addition law. Put the two hexagons in the same order as the prose. The commutativity hypothesis will be supplied separately where needed.
-/

structure BrdHex {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) (r : G → G → Int) : Prop where
  right : ∀ x y z, r x (m.op y z) =
    r x y + r x z + w y x z - w x y z - w y z x
  left : ∀ x y z, r (m.op x y) z =
    r y z + r x z + w x y z + w z x y - w x z y

def brdDouble {G : Type} (r : G → G → Int) (x y : G) : Int :=
  r x y + r y x

/-!

**Proposition 37.1 · A double crossing splits.** In the additive hexagon equations the double crossing with y + z equals the sum of the double crossings with y and z.

**Proof.** Use the first hexagon on r(x,y+z) and the second on r(y+z,x). The associator on y,x,z appears with opposite signs, as do those on x,y,z and y,z,x. The four crossing terms left over form the two required pairs. In scalar form this makes double crossing multiplicative in the second variable.
-/

theorem brdSplitRight {G : Type} (m : BrdGroup G) (w : BrdTriple G)
    (r : G → G → Int) (h : BrdHex m w r) (x y z : G) :
    brdDouble r x (m.op y z) =
      brdDouble r x y + brdDouble r x z := by
  unfold brdDouble
  rw [h.right, h.left]
  omega

/-!

**Corollary 37.2 · The other variable.** The double crossing with x + y in the first place also splits.

**Proof.** Exchange the arguments of each double crossing. Its two summands reverse order, leaving their sum unchanged. Apply Proposition 37.1 and exchange the arguments back. Such a function, additive separately in both inputs, becomes a bicharacter in multiplicative notation.
-/

theorem brdSplitLeft {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) (r : G → G → Int) (h : BrdHex m w r)
    (x y z : G) :
    brdDouble r (m.op x y) z =
      brdDouble r x z + brdDouble r y z := by
  have k := brdSplitRight m w r h z x y
  unfold brdDouble at k ⊢
  omega

/-!

**Exercise 37.3 · Reversing the crossings.** Show in additive coordinates that the negative transpose of the crossing table solves both hexagons with the same associator.

**Solution.** In the first equation for the new table, the left side is the negative of an old crossing with a bundle in the first slot. Use the old second equation. After negation the three associator contributions have just the signs needed by the new first equation. The other calculation exchanges the roles. This constructs the reverse braiding on the original monoidal category.
-/

theorem brdReverse {G : Type} (m : BrdGroup G) (w : BrdTriple G)
    (r : G → G → Int) (h : BrdHex m w r) :
    BrdHex m w (fun x y => -r y x) := by
  constructor
  · intro x y z
    have j := h.left y z x
    omega
  · intro x y z
    have j := h.right z x y
    omega

/-!
## The two-line hexagons

For the two element group write s for the exponent on the odd self-crossing. Both unit entries have exponent zero. The following predicates spell out the two equations directly in fourth roots. The arguments still carry degrees, so adding two of them means exclusive or.
-/

def brdR (s : Fin 4) (x y : Bool) : Fin 4 :=
  if x && y then s else 0

def BrdRight (t s : Fin 4) : Prop :=
  ∀ x y z : Bool, brdR s x (y ^^ z) =
    brdR s x y + brdR s x z + brdW t y x z -
    brdW t x y z - brdW t y z x

def BrdLeft (t s : Fin 4) : Prop :=
  ∀ x y z : Bool, brdR s (x ^^ y) z =
    brdR s y z + brdR s x z + brdW t x y z +
    brdW t z x y - brdW t x z y

/-!

**Exercise 37.4 · One test triple.** Determine the conditions on s and t supplied separately by the first and second hexagons.

**Solution.** Inserting a unit degree makes every associator exponent zero, and the remaining crossings agree by normalization. On the all-odd triple the first equation is 0 = s + s − t. The second is 0 = s + s + t. The pentagon reconciles the two conditions because t is its own negative when doubled t is zero.
-/

theorem brdHexTests : ∀ t s : Fin 4,
    (BrdRight t s ↔ s+s = t) ∧ (BrdLeft t s ↔ s+s+t = 0) := by
  unfold BrdRight BrdLeft
  decide

/-!
# 38. The super sign

A symmetric braiding satisfies c(Y,X) c(X,Y) = id for every pair of objects. Even after imposing symmetry, the braiding on the untwisted two-line category is not unique. In the hexagons put t = 0. On two odd inputs the crossing scalar can be either square root of one. With the positive root the braiding is the ordinary flip. Taking the negative root gives the category of super vector spaces with parity-preserving morphisms.

For homogeneous vectors v and w of degrees x and y, pass from v ⊗ w to w ⊗ v with the sign negative exactly when both degrees are odd. This is the Koszul sign. Its dependence on degrees is essential. The sum of a nonzero even and a nonzero odd vector has no single parity. Always split such an input into homogeneous parts before applying the rule.
-/

def brdSuper (x y : Bool) : Fin 4 := brdR 2 x y

/-!

**Proposition 38.1 · A symmetric solution.** With the ordinary associator, the super sign satisfies both hexagons and its double crossing is trivial on every pair.

**Proof.** Exchanging an odd vector with a pair counts the two odd constituents modulo two. Their total degree is odd precisely when there is exactly one odd constituent. The product of the two exchange signs therefore equals the sign for the bundle. The same count applies with the pair on the other side. Exchanging twice squares an identical sign, giving one.
-/

theorem brdSuperLaw :
    BrdRight 0 2 ∧ BrdLeft 0 2 ∧
      ∀ x y, brdSuper x y + brdSuper y x = 0 := by
  unfold BrdRight BrdLeft
  decide

/-!
## A multiplication in a symmetric category

An algebra object consists of a multiplication m from A ⊗ A to A and a unit from the tensor unit to A, satisfying the associative and unit diagrams. In a braided category call it commutative if m after c(A,A) equals m. For the super sign this means that two homogeneous inputs can be interchanged in a product at the cost of their exchange sign. In particular every odd element a of a commutative super algebra satisfies a² = −a². Over the complex numbers this implies a² = 0. The step uses that two is invertible.

One can build such an algebra by taking two odd generators u and v, imposing u squared and v squared zero and vu = −uv. Every word reduces to a linear combination of 1, u, v, uv. For independence take the four-dimensional space with exactly those basis symbols. Define left action of u by sending 1 to u and v to uv, with zero elsewhere. Let v send 1 to v and u to −uv, again with zero elsewhere. These maps square to zero and anticommute by inspection on the basis. Thus they define an action of the presented algebra. Acting on 1 by the four proposed basis words gives four independent vectors, proving the claim. The even subspace has basis 1, uv. The odd subspace has basis u, v.
-/

def brdSwapWord (p : Int × Int) : Int × Int := (-p.2, -p.1)

/-!

**Exercise 38.2 · The degree-two relation.** Before passing to the quotient, record the integral coefficients of uv and vu as a pair. The signed exchange sends (a,b) to (−b,−a). Determine its fixed pairs and the image of such a pair in the quotient.

**Solution.** A fixed pair has b = −a, and this equation suffices. Its image has coefficient a − b = 2a on uv. Thus the invariant combination uv − vu descends to twice uv, whereas the ordinary symmetric combination uv + vu descends to zero. This distinction matters when identifying invariants with a quotient via an averaging operator.
-/

theorem brdWord (a b : Int) :
    (brdSwapWord (a,b) = (a,b) ↔ b = -a) ∧
    (brdSwapWord (a,b) = (a,b) → a-b = 2*a) := by
  simp only [brdSwapWord, Prod.mk.injEq]
  omega

/-!
## Why a differential needs the sign

Take two vector spaces with parity and odd linear operators d and e, each squaring to zero. On homogeneous tensors form D(v ⊗ w) by adding d(v) ⊗ w to v ⊗ e(w) times the sign determined by the degree of v. This sign is the cost of passing the odd operation e over v. The operators need not be morphisms of the category of parity-preserving maps. The calculation takes place on the underlying graded vector space.
-/

def brdParitySign (x : Bool) : Int := if x then -1 else 1

/-!

**Lemma 38.3 · Crossing an odd map.** Toggling the degree of the first factor negates the coefficient of the second operator. In particular the two mixed coefficients in D squared sum to zero.

**Proof.** The signs on the two possible degrees are opposite. If d is applied first, the term d(v) ⊗ e(w) receives the sign of the toggled degree. If e is applied first, this same tensor receives the sign of the original degree. Their coefficients add to zero. The two unmixed terms vanish by the hypotheses on d and e, so D squared is zero.
-/

theorem brdMixed (x : Bool) :
    brdParitySign (!x) = -brdParitySign x ∧
    brdParitySign (!x) + brdParitySign x = 0 := by
  cases x <;> decide

/-!

**Exercise 38.4 · Uniqueness of the correction.** A proposed rule gives integer coefficient f(x) to the second operator, with f(0) = 1. Suppose the two mixed coefficients cancel in every degree. Find f.

**Solution.** Test the even degree. The first summand has coefficient f(1) and the second has coefficient one, forcing f(1) = −1. These two values exhaust the degrees, and Lemma 38.3 verifies them. The ordinary unsigned rule would give coefficient two on a product of two nonzero images.
-/

theorem brdOnlySign (f : Bool → Int) (h : f false = 1)
    (cancel : ∀ x, f (!x) + f x = 0) :
    f = brdParitySign := by
  have j := cancel false
  change f true + f false = 0 at j
  funext x
  cases x
  · exact h
  · change f true = -1
    omega

/-!
# 39. The semion and its reverse

Keep the two simple lines but give the odd triple associator scalar negative one. The first hexagon on three odd inputs now requires the square of the odd self-crossing to be negative one. The second hexagon agrees, since the inverse of negative one is itself. Both i and negative i occur. A positive crossing of the odd line with itself can have order four even though this object has tensor order two.

Use the name semion for the choice i, and reverse semion for negative i. These names specify a choice of which crossing is called positive. They will also be our smallest examples of nondegenerate braidings. To collect the entire calculation define a braided table by the pentagon and both hexagons. The parameters t and s are the associator and crossing exponents, respectively.
-/

def BrdTable (t s : Fin 4) : Prop :=
  BrdPent t ∧ BrdRight t s ∧ BrdLeft t s

/-!

**Theorem 39.1 · The four tables.** A pair (t,s) is a braided table precisely when t = s + s modulo four. For each of the four crossing exponents there is exactly one compatible associator exponent.

**Proof.** The first hexagon forces the displayed condition. Conversely twice t is now four copies of s, hence zero, which gives the pentagon. Also s + s + t is twice t, giving the second hexagon. Reading s in the order 0, 1, 2, 3 gives the ordinary flip, semion, super sign and reverse semion. This list covers every complex solution because squaring the odd crossing twice must give one.
-/

theorem brdFour (t s : Fin 4) :
    BrdTable t s ↔ t = s + s := by
  unfold BrdTable
  rw [brdSignTest, (brdHexTests t s).1, (brdHexTests t s).2]
  omega

/-!
## Comparing the braidings

A braided monoidal functor with tensorator j must preserve crossings as well as associators. From a pair of image lines one can multiply via j and then apply the source crossing r. Or one can apply the target crossing r' and then multiply in the new order. The equality is j(x,y) r(x,y) = r'(x,y) j(y,x). At x = y the same nonzero tensorator appears on each route. The self-crossing is therefore an invariant. Since every automorphism fixes the unique nontrivial degree, our four tables give four distinct braided equivalence classes. By Chapter 35 they give just two monoidal equivalence classes after forgetting the braiding.
-/

def BrdCompare (s u : Fin 4) (j : Bool → Bool → Fin 4) : Prop :=
  ∀ x y, j x y + brdR s x y = brdR u x y + j y x

/-!

**Proposition 39.2 · Detecting inequivalence.** For two of the above crossing tables the phase comparison equation admits a pair assignment exactly when the crossing exponents agree.

**Proof.** At the odd pair both tensorator exponents are the same. Cancel them in the additive group modulo four. For equal exponents the constant zero tensorator works on every pair. The necessity argument remains valid even if arbitrary complex scalars are allowed in the comparison.
-/

theorem brdComparison (s u : Fin 4) :
    (∃ j, BrdCompare s u j) ↔ s = u := by
  constructor
  · rintro ⟨j, h⟩
    have e := h true true
    change j true true + s = u + j true true at e
    omega
  · rintro rfl
    refine ⟨fun _ _ => 0, ?_⟩
    intro x y
    change 0 + brdR s x y = brdR s x y + 0
    omega

/-!

**Exercise 39.3 · Which tables are symmetric?** Classify the braided tables for which every double crossing is trivial.

**Solution.** Only the odd pair can give a nonzero double-crossing exponent, and there the exponent is s + s. By the theorem this equals t, so symmetry is equivalent to the trivial associator in this family. The equality of these two tests is special to the family. It need not persist for larger groups.
-/

theorem brdSymmetry (t s : Fin 4) (h : BrdTable t s) :
    (∀ x y, brdR s x y + brdR s y x = 0) ↔ t = 0 := by
  rw [(brdFour t s).mp h]
  constructor
  · intro k
    exact k true true
  · intro k x y
    cases x <;> cases y <;> first | rfl | exact k

/-!

**Exercise 39.4 · A mirror calculation.** Replace the positive crossing by the inverse crossing with arguments reversed. Show that the new table still works with the original associator. When is the self-crossing unchanged?

**Solution.** The odd entry becomes −s. Its double is −t, which is t by the pentagon. For −s to equal s we need twice s to vanish, exactly the case t = 0. Thus reflection exchanges the two semion theories and fixes both symmetric ones.
-/

theorem brdMirror (t s : Fin 4) (h : BrdTable t s) :
    BrdTable t (0-s) ∧ (0-s = s ↔ t = 0) := by
  have e := (brdFour t s).mp h
  rw [brdFour]
  omega

/-!
# 40. Exchanging three strands

Draw three incoming strands labeled x,y,z and choose the association (xy)z at both ends of a braid, with the outgoing order determined by the braid. Denote interchange in the first two positions by L and in the last two by R. Read a word in chronological order. In a braided category LRL and RLR must agree. This is the braid relation, or the braid form of the Yang–Baxter equation.

**Figure 40 · Moving three strands.** Read downwards. On the left exchange positions one and two, then two and three, then one and two. The other side begins and ends with the second exchange. The uninterrupted strand passes over at each crossing.

To see why, first suppress parentheses by coherence. Moving x past the ordered pair y,z is two consecutive crossings by the first hexagon. Use naturality of this bundled crossing with respect to the morphism c(y,z) on its second input. On one side x moves all the way across before y and z cross. On the other y and z cross first and x moves across the new pair. Expanding the two bundled crossings yields exactly the two braid words. Crossings in positions separated by at least one intervening generator commute by functoriality of tensor. Together with invertibility this gives an action of the braid group on each tensor power of a single object. With distinct objects the words instead give maps between the various orders.

## Keeping the associators in view

For scalar data, L has exponent r(x,y). To implement R, reassociate forward, cross y with z and then reassociate backward on x,z,y. Its exponent contains a difference of associators. The correction can disappear in a special table even when the associator itself is nontrivial.
-/

def brdLast {G : Type} (w : BrdTriple G) (r : G → G → Int)
    (x y z : G) : Int :=
  w x y z + r y z - w x z y

/-!

**Theorem 40.1 · A scalar braid relation.** Assume integral crossing and associator exponents satisfying the hexagons on a commutative group. The total exponent for LRL equals that for RLR, with the labels updated after each crossing.

**Proof.** The three pairwise crossing terms are the same on the two routes. For the remaining terms write the first hexagon twice, once for y,z and once for z,y. Commutativity makes the two bundled crossings identical. Subtracting gives exactly the needed identity among the six signed associator terms. This proof shows why permuting the labels in the corrections matters.
-/

theorem brdBraid {G : Type} (m : BrdGroup G)
    (comm : ∀ a b, m.op a b = m.op b a)
    (w : BrdTriple G) (r : G → G → Int)
    (h : BrdHex m w r) (x y z : G) :
    r x y + brdLast w r y x z + r y z =
      brdLast w r x y z + r x z + brdLast w r z x y := by
  have j := h.right x y z
  have k := h.right x z y
  rw [comm y z] at j
  unfold brdLast
  omega

/-!

**Lemma 40.2 · The special cancellation.** On the two-line tables the exponent for the last crossing reduces to the bare pair exponent for all degrees. This holds even before imposing a hexagon.

**Proof.** The associator exponent is supported on the all-odd triple. Interchanging its last two inputs leaves the support and value unchanged. Thus its forward and backward contributions cancel. This argument concerns a specific chosen formula for the associator.
-/

theorem brdLastPair (t s : Fin 4) (x y z : Bool) :
    brdW t x y z + brdR s y z - brdW t x z y =
      brdR s y z := by
  have e : brdW t x y z = brdW t x z y := by
    cases x <;> cases y <;> cases z <;> rfl
  rw [e]
  omega

/-!
Track the output order as well as the phase. A state stores three degrees followed by the total exponent already accumulated. In this convention, the initial exponent is normally zero. Permitting an arbitrary initial value makes it possible to insert the calculation into a longer word.
-/

abbrev BrdState := Bool × Bool × Bool × Fin 4

def brdL (s : Fin 4) : BrdState → BrdState
  | (x,y,z,a) => (y,x,z,a + brdR s x y)

def brdRightMove (s : Fin 4) : BrdState → BrdState
  | (x,y,z,a) => (x,z,y,a + brdR s y z)

/-!

**Exercise 40.3 · A calculation with labels.** Check the braid relation on the whole state for any crossing parameter s. Describe the common answer.

**Solution.** Both routes end in order z,y,x. The first adds the exponents for (x,y), (x,z), (y,z), and the second adds them in the reverse order. Finite phase addition is commutative and associative, so these operations agree for every starting exponent. This verifies the local relation on all homogeneous triples in the two-line example.
-/

theorem brdMoves (s : Fin 4) (p : BrdState) :
    brdL s (brdRightMove s (brdL s p)) =
      brdRightMove s (brdL s (brdRightMove s p)) := by
  rcases p with ⟨x,y,z,a⟩
  change (z,y,x,a + brdR s x y + brdR s x z + brdR s y z) =
    (z,y,x,a + brdR s y z + brdR s x z + brdR s x y)
  simp only [Prod.mk.injEq, true_and]
  omega

/-!

**Exercise 40.4 · When permutation data lose a phase.** For a semion crossing, apply the first generator twice and four times on a state with the first two degrees odd. Compare the results with the empty word.

**Solution.** The permutation after two steps is already the identity, while the phase has increased by two. This changes the scalar by a sign. After four steps the phase has increased by four and returns to the original residue. Consequently this action cannot factor through the symmetric group. In the two symmetric examples the additional relation that each generator squares to the identity holds on all inputs.
-/

theorem brdPeriod (z : Bool) (a : Fin 4) :
    let p : BrdState := (true,true,z,a)
    let q := brdL 1 (brdL 1 p)
    q ≠ p ∧ brdL 1 (brdL 1 q) = p := by
  revert z a
  decide

/-!
# 41. Transparent charges

The monodromy of X and Y is the endomorphism of X ⊗ Y obtained by crossing X over Y and then Y over X. An object X is transparent when this endomorphism is the identity for every Y. The full subcategory of transparent objects is the Müger center. A braided fusion category is called nondegenerate when its transparent objects are precisely the sums of copies of the unit.

For a pointed category on a finite abelian group A put b(x,y) = r(x,y) r(y,x). Chapter 37 showed by cancellation of associators that b is a symmetric bicharacter. The radical of b consists of those x with b(x,y) = 1 for all y. Multiplicativity in the first variable makes the radical a subgroup. If an object has a nonzero component in a degree x outside the radical, choose y with b(x,y) different from one and tensor with the line in degree y. On that component the monodromy is a nonidentity scalar. Conversely, if every supported degree belongs to the radical, all monodromies are the identity on every homogeneous summand. Thus transparency is exactly support in the radical.

For a semion, the value of b on the odd pair is negative one. The only transparent degree is zero. For the super sign, that same value is positive one, so the entire category is transparent. A single self-crossing and a double crossing answer different questions.

## A four-line model

Write P for the group of pairs of bits with coordinatewise addition modulo two. Denote the elements by 0, e = (1,0), m = (0,1) and f = (1,1). Give Vec(P) the ordinary associator. For x = (a,b) and y = (c,d), define r(x,y) to be negative one when a and d are both one, and positive one otherwise. In the traditional notation for charges and fluxes e is electric, m magnetic, and f their composite. The code records a negative sign by true. Thus product of signs is exclusive or and a trivial sign is false.
-/

abbrev BrdPlane := Bool × Bool

local instance brdForall (p : BrdPlane → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h ⟨a,b⟩ => h a b, fun h a b => h (a,b)⟩

def brdZero : BrdPlane := (false,false)
def brdE : BrdPlane := (true,false)
def brdM : BrdPlane := (false,true)
def brdF : BrdPlane := (true,true)

def brdPlus (x y : BrdPlane) : BrdPlane :=
  (x.1 ^^ y.1, x.2 ^^ y.2)

def brdCross (x y : BrdPlane) : Bool := x.1 && y.2

def brdPol (x y : BrdPlane) : Bool :=
  brdCross x y ^^ brdCross y x

/-!

**Proposition 41.1 · A crossing on the plane.** The four-line crossing table is multiplicative separately in each argument. It therefore satisfies both untwisted hexagons.

**Proof.** With a fixed first input, the sign is constantly positive if its first bit is zero, and otherwise reads the second bit of the other input. Either rule takes a sum to a product. The corresponding calculation for a fixed second input reads the first bit. In particular both unit entries are positive.
-/

theorem brdPlaneHex : ∀ x y z : BrdPlane,
    brdCross x (brdPlus y z) = (brdCross x y ^^ brdCross x z)
    ∧ brdCross (brdPlus x y) z =
      (brdCross x z ^^ brdCross y z) := by
  decide

/-!

**Theorem 41.2 · Two probes suffice.** A degree is transparent exactly when its monodromies against e and m are both trivial, and this happens only for the zero degree.

**Proof.** The monodromy exponent against e is the second bit, and that against m is the first bit. If both vanish the degree is zero. Conversely both factors in the monodromy of the zero degree against any degree equal one. This proves nondegeneracy even though every degree has trivial monodromy with itself.
-/

theorem brdPlaneTest : ∀ x : BrdPlane,
    ((∀ y, brdPol x y = false) ↔
      brdPol x brdE = false ∧ brdPol x brdM = false) ∧
    ((∀ y, brdPol x y = false) ↔ x = brdZero) := by
  decide

/-!

**Exercise 41.3 · Centralizing a smaller category.** The centralizer of a collection of objects consists of those with trivial monodromy against the collection. Find the degrees centralizing the subcategory supported on 0 and e. Repeat for the subcategory supported on 0 and f.

**Solution.** The zero probe gives no restriction. The e probe requires vanishing of the second bit, leaving 0 and e. The f probe gives the sum of the two bits, so it forces them to agree and leaves 0 and f. Each of these two subcategories is its own centralizer inside the four-line example.
-/

theorem brdCentralizers : ∀ x : BrdPlane,
    (brdPol x brdE = false ↔ x = brdZero ∨ x = brdE) ∧
    (brdPol x brdF = false ↔ x = brdZero ∨ x = brdF) := by
  decide

/-!

**Exercise 41.4 · A missing distinction.** Can monodromy alone decide whether a simple line has positive self-crossing? Compare e with f in the four-line example using each as its own probe. Then compare the two-line symmetric theories using the entire monodromy table.

**Solution.** Both e and f have trivial self-monodromy, yet their self-crossings have opposite signs. This first test uses only diagonal entries of the table. For the stronger question, both two-line symmetric theories have the same all-trivial monodromy table on every pair. Their odd self-crossings are still different. We check the two tests together.
-/

theorem brdLost :
    (brdPol brdE brdE = brdPol brdF brdF ∧
      brdCross brdE brdE ≠ brdCross brdF brdF) ∧
    ((∀ x y, brdR 0 x y + brdR 0 y x =
      brdR 2 x y + brdR 2 y x) ∧ brdR 0 true true ≠
      brdR 2 true true) := by
  decide

/-!
# 42. Twists and quadratic forms

A twist is a natural automorphism θ of the identity, trivial on the unit and obeying the balancing equation. On X ⊗ Y the twist is the tensor product of the two individual twists followed by the monodromy. A ribbon twist also respects duals, meaning that the twist of a dual object is the dual of the twist. On a simple line the linear dual of a scalar has the same scalar. There is no complex conjugation in this statement.

On a pointed braided fusion category define q(x) = r(x,x), the self-crossing scalar. We claim that q(x+y) = q(x) q(y) b(x,y). One might try to split both arguments of r as if it were a bicharacter. That would discard exactly the terms distinguishing a semion from the super sign. Instead we shall keep all the terms and use the pentagon once.

## Polarizing the diagonal

**Theorem 42.1 · Diagonal identity.** For integral exponents satisfying the pentagon and both hexagons on a commutative degree group, the diagonal exponent on a sum is the sum of the diagonal exponents plus the double-crossing exponent.

**Proof.** Expand r(x+y,x+y) with the second hexagon, obtaining two crossings with a bundle and three associator terms. Expand both remaining crossings with the first hexagon. In r(y,x+y) only the correction −ω(y,x,y) remains. In r(x,x+y) the correction is −ω(x,y,x). These cancel the three outer terms by evaluating the pentagon at x,y,x,y and using commutativity of the degree law. The argument uses only addition and additive inverses. It therefore also works for multiplicative complex scalars.
-/

theorem brdPolarize {G : Type} (m : BrdGroup G)
    (comm : ∀ a b, m.op a b = m.op b a)
    (w : BrdTriple G) (r : G → G → Int)
    (p : BrdCocycle m w) (h : BrdHex m w r) (x y : G) :
    r (m.op x y) (m.op x y) =
      r x x + r y y + brdDouble r x y := by
  have a := p x y x y
  rw [brdShort, brdLong, comm y x] at a
  have b := h.left x y (m.op x y)
  have c := h.right x x y
  have d := h.right y x y
  unfold brdDouble
  omega

/-!
The preceding identity for q is the balancing equation on homogeneous vectors. Also b(x,x) = q(x) squared. Multiplicativity gives b(x,−x) equal to the reciprocal of this square. Substitute y = −x into balancing and use q(0) = 1. The result is q(−x) = q(x). Thus q supplies a ribbon twist. A function on a finite abelian group with q(0) = 1, q(−x) = q(x) and a bicharacter as its polarization is called a quadratic form here. The pair of the group and this form is called a pre-metric group, or a metric group when the polarization is nondegenerate.

This proof establishes how to extract a quadratic form. The much deeper converse classifies pointed braided fusion categories up to braided equivalence by isometry classes of pre-metric groups. We will use explicit tables in place of that classification theorem. In the four-line example q is negative only at f. In the semion example it takes value i at the odd degree.
-/

def brdQuad (x : BrdPlane) : Bool := brdCross x x

/-!

**Proposition 42.2 · The four-line polarization.** For the sign-valued quadratic form on P, the value on a sum is the product of the two values and the monodromy sign.

**Proof.** Write the inputs as (a,b) and (c,d). The exponent of the sign on their sum is (a+c)(b+d) modulo two. The diagonal terms ab and cd contribute the old values. The cross terms ad and cb are the exponent of the monodromy. This is the same cancellation as in the preceding calculation, now with every associator equal to one.
-/

theorem brdPlaneBalance : ∀ x y : BrdPlane,
    brdQuad (brdPlus x y) =
      ((brdQuad x ^^ brdQuad y) ^^ brdPol x y) := by
  decide

/-!
## The choice of ribbon structure

If θ and θ' are two twists on the same pointed category, their ratio χ is multiplicative, since the monodromy factors cancel in the two balancing equations. Conversely multiplying any twist by a character gives a twist. If both twists obey duality then χ(−x) = χ(x), while multiplicativity says χ(−x) is the inverse of χ(x). Thus the allowable changes of ribbon structure are precisely the characters of order dividing two. A braiding and a chosen ribbon structure are separate pieces of data.
-/

def brdTw (a : Fin 4) (x : Bool) : Fin 4 :=
  if x then a else 0

def BrdBalance (s a : Fin 4) : Prop :=
  ∀ x y : Bool, brdTw a (x ^^ y) =
    brdTw a x + brdTw a y + brdR s x y + brdR s y x

/-!

**Exercise 42.3 · Two twists on a semion.** Find all normalized twists with fourth-root values for a fixed two-line crossing s, and specialize to s = 1.

**Solution.** All inputs are self-dual, so the ribbon condition is automatic. Only the odd pair gives a restriction. It says that twice the sum of the twist and crossing exponents vanishes. Modulo four this is exactly equality of their parities. The twist exponent is s or s + 2, giving i or negative i in the semion case.
-/

theorem brdTwistList : ∀ s a : Fin 4,
    BrdBalance s a ↔ a = s ∨ a = s + 2 := by
  unfold BrdBalance
  decide

/-!

**Exercise 42.4 · The ribbon dimension.** Evaluate a closed odd strand by creating an odd pair, applying the twist to one factor, crossing the two factors and capping. Use the cap exponent zero and the corrected cup of Chapter 36. Which twist gives positive dimension?

**Solution.** The exponent around this diagram is t + a + s, with t = 2s. The choice a = s gives 4s, so the dimension is one. The other twist shifts the exponent by two, making the dimension negative one. The simple unit has dimension one throughout. More generally for the twist q on a pointed category the analogous product is q(x) r(x,−x) divided by ω(x,−x,x). The first hexagon on x,−x,x makes this ratio one. We use this positive dimension choice from here on.
-/

theorem brdDimension (t s a : Fin 4)
    (h : BrdTable t s) (k : BrdBalance s a) :
    (t + a + s = 0 ↔ a = s) ∧ (t + a + s = 2 ↔ a = s+2) := by
  have p := (brdFour t s).mp h
  have u := (brdTwistList s a).mp k
  omega

/-!
# 43. Fourier inversion from double crossings

Let A be a finite abelian group of order N with nondegenerate symmetric bicharacter b. Put the entries b(x,y) into a matrix with rows indexed by x and columns by y. For each fixed x this row is a character of A. Two rows coincide exactly when their difference label lies in the radical. Thus nondegeneracy turns a list of probes into a complete set of N distinct characters.

Why do these rows form a basis? A nontrivial character χ has sum zero. Choose t with χ(t) different from one and reindex the sum by y going to y+t. The same sum is now multiplied by χ(t), forcing it to vanish. For the trivial character the sum is N. Character values here are roots of unity because A is finite, so complex conjugation inverts them. The Hermitian inner product of rows x and z is the sum of the character belonging to x−z. The rows are orthogonal, each of squared length N.

## A modular convention

A modular category here is a ribbon fusion category with invertible matrix of traced double crossings. For the positive ribbon structure of Chapter 42 the simple dimensions are one, so the trace matrix just described has entries b(x,y). We shall use its version S with the second input dualized. Thus S(x,y) is the inverse of b(x,y). This convention is convenient for the modular relation in Chapter 44. The two matrices differ by a column permutation. We leave S unnormalized until the last step.

Acting on a function h on A, S sums h(y) times the inverse of b(x,y) over y. Applying it twice gives the coefficient at h(z) as the sum of the character inverse to b(x+z,−), using the dash to indicate its free argument. The orthogonality calculation therefore gives S squared equal to N times charge conjugation, the permutation sending h(x) to h(−x). In particular S is invertible. Conversely a radical element different from zero forces repeated rows and singularity. This proves the modularity criterion directly for the pointed examples.

For exact arithmetic on P all character entries are signs. We use integer amplitudes in place of complex amplitudes and sum over the four charges in the order 0, e, m, f.
-/

def brdSum (h : BrdPlane → Int) : Int :=
  h brdZero + h brdE + h brdM + h brdF

def brdS (x y : BrdPlane) : Int := brdParitySign (brdPol x y)

def brdFourier (h : BrdPlane → Int) (x : BrdPlane) : Int :=
  brdSum (fun y => brdS x y * h y)

/-!

**Lemma 43.1 · Row orthogonality.** On P the sum of the products of corresponding entries of rows x and z equals four if x = z, and zero otherwise.

**Proof.** Each entry is its own inverse. The product row reads the character associated to the sum of x and z. If this sum vanishes, all entries equal one. Otherwise exactly two entries are negative, since translation by a point on which the character is negative exchanges its two fibers. The finite proof evaluates all sixteen row pairs.
-/

theorem brdRows : ∀ x z : BrdPlane,
    brdSum (fun y => brdS x y * brdS z y) =
      if x = z then 4 else 0 := by
  decide

/-!

**Theorem 43.2 · Inversion on four charges.** For every integer-valued h on P, applying its unnormalized transform twice gives four times h at each point.

**Proof.** Expand the two finite sums. The coefficient of h(z) at output x is the row inner product from Lemma 43.1 by symmetry. All terms disappear except four copies of h(x). Every charge is self-dual in P. The checked proof expands the sign combinations directly, without dividing in the integers.
-/

theorem brdInversion (h : BrdPlane → Int) (x : BrdPlane) :
    brdFourier (brdFourier h) x = 4 * h x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [brdFourier, brdSum, brdS, brdPol, brdCross,
      brdParitySign, brdZero, brdE, brdM, brdF] <;> omega

/-!
## Reconstructing fusion

The simple fusion coefficient with inputs x,y and output z equals one exactly when x+y = z. Orthogonality computes it as the average over t of S(x,t) S(y,t) times the complex conjugate of S(z,t). Indeed, the product inside the average is the character assigned to x+y−z. This is the pointed form of the Verlinde formula. In the general formula one must take account of the unit row and of the chosen normalization. Here the unnormalized unit row is constant one.

**Exercise 43.3 · An integer reconstruction.** Recover the four-line fusion coefficient from the three rows without any use of division in the calculation.

**Solution.** Multiply the desired coefficient by four. Since the entries are real signs, complex conjugation does nothing. Summing the triple product gives four for z = x+y and zero for the three other possibilities. For example the rows for e and m multiply componentwise to the row for f.
-/

theorem brdVerlinde : ∀ x y z : BrdPlane,
    brdSum (fun t => brdS x t * brdS y t * brdS z t) =
      if brdPlus x y = z then 4 else 0 := by
  decide

/-!

**Exercise 43.4 · Translating an input.** Show that replacing h(y) by h(y+t) multiplies the transform at x by the corresponding sign S(x,t).

**Solution.** Substitute z = y+t in the original sum. Since t is self-inverse, the old y equals z+t. The character law extracts S(x,t), leaving the original transform. In coordinates the four possible translations merely permute four entries. The code checks that each permutation changes the signed sum by exactly this factor, for arbitrary input amplitudes.
-/

theorem brdTranslate (h : BrdPlane → Int) (x t : BrdPlane) :
    brdFourier (fun y => h (brdPlus y t)) x =
      brdS x t * brdFourier h x := by
  rcases x with ⟨a,b⟩
  rcases t with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [brdFourier, brdSum, brdS, brdPol, brdCross, brdPlus,
      brdParitySign, brdZero, brdE, brdM, brdF] <;> omega

/-!
# 44. Gauss sums and a modular relation

The semion and reverse semion have the same S matrix. What numerical experiment can tell them apart? Add the twist values, obtaining 1 + i in one case and 1 − i in the other. For a metric group (A,q) write τ for this sum of q(x) over A. It is the positive Gauss sum in our convention. In a general ribbon fusion category one inserts the squared simple dimension as the weight of each twist.

All the values of q in a finite metric group are roots of unity. Indeed, b(x,x) equals q(x) squared by applying the defining properties to x and −x. The former has finite order by the character law, so q(x) also has finite order. To compute the squared absolute value of τ, sum q(x) divided by q(y) over all x,y and put x = y+t. The ratio becomes q(t) b(t,y). Summing first over y annihilates every nonzero t by nondegeneracy and retains N copies of q(0). Thus the squared absolute value is N. The normalized Gauss sum τ divided by the positive square root of N has absolute value one.

## Completing the square without dividing by two

Let T be diagonal with T(x,x) = q(x), and let S be the unnormalized inverse-pairing matrix from Chapter 43. For any a, the sum over z of q(z) divided by b(z,a) is τ divided by q(a). In fact the summand is q(z−a) divided by q(a), directly from balancing and duality. This works on groups of even order, where completing a square by halving a linear coefficient would be suspect.

Form the matrix product ST, so T acts first on column vectors. The entry at x,y of its square is q(y) times the shifted sum for a = x+y. By balancing this is τ divided by the product q(x) b(x,y). Multiply by ST once more. The entry becomes τ q(y) divided by q(x), times the sum over z of the inverse of b(z,x+y). This last sum vanishes unless y = −x. In that case the ratio of the two twists is one and the sum is N. We obtain (ST) cubed equal to τ times S squared.

Dividing S by the positive square root of N turns its square into charge conjugation. The cube relation then has the normalized Gauss sum as its scalar. This is the projective factor in the familiar modular group relation for our choice of S and T. Changing the convention for the crossing or taking the opposite Fourier kernel can change the displayed relation, so retaining a two-line test is useful.
-/

def brdQSign (x : BrdPlane) : Int := brdParitySign (brdQuad x)

/-!

**Proposition 44.1 · The four-line Gauss sum.** The sum of the four twist signs is two. Its Fourier transform as a function of the probe is twice the same sign table.

**Proof.** The signs in the order 0,e,m,f are positive, positive, positive, negative. Their sum is two. The shifted summation formula says that the transform at a is two divided by the sign at a, and each sign is its own reciprocal. Direct calculation on the four rows gives the same result.
-/

theorem brdGaussPlane :
    brdSum brdQSign = 2 ∧
    ∀ a, brdFourier brdQSign a = 2 * brdQSign a := by
  decide

/-!
## A check in Gaussian integers

For a semion, S has rows (1,1) and (1,−1). The diagonal entries of T are 1 and i. To compute without complex approximation, store the column (a + bi, c + di) by four integers in order. The product ST sends it to the column with entries a − d + (b + c)i and a + d + (b − c)i. Multiplication of one entry u + vi by 1 + i gives u − v + (u + v)i. We implement precisely these operations.
-/

abbrev BrdColumn := Int × Int × Int × Int

def brdHad : BrdColumn → BrdColumn
  | (a,b,c,d) => (a+c,b+d,a-c,b-d)

def brdST : BrdColumn → BrdColumn
  | (a,b,c,d) => (a-d,b+c,a+d,b-c)

def brdTimesGauss : BrdColumn → BrdColumn
  | (a,b,c,d) => (a-b,a+b,c-d,c+d)

/-!

**Lemma 44.2 · Scaling the column.** The square of S doubles both Gaussian entries of every column.

**Proof.** Adding the sum and difference of the two inputs gives twice the first. Subtracting gives twice the second. Apply the argument to real and imaginary parts separately. Both degrees are self-dual, so this is also the charge-conjugation formula with N = 2.
-/

theorem brdHadSquare (a b c d : Int) :
    brdHad (brdHad (a,b,c,d)) = (2*a,2*b,2*c,2*d) := by
  simp only [brdHad, Prod.mk.injEq]
  omega

/-!

**Theorem 44.3 · The semion modular relation.** Apply ST three times to any Gaussian integer column. The result is the same as applying S twice and multiplying both entries by 1 + i.

**Proof.** On the first application replace the two complex entries u,v by u + iv and u − iv. The second gives (1 + i)(u + v) and (1 − i)(u − v). Since i times (1 − i) equals 1 + i, the third application returns twice (1 + i) times the initial column. The preceding lemma identifies the factor two with the square of S.
-/

theorem brdCube (p : BrdColumn) :
    brdST (brdST (brdST p)) =
      brdTimesGauss (brdHad (brdHad p)) := by
  rcases p with ⟨a,b,c,d⟩
  simp only [brdST, brdTimesGauss, brdHad, Prod.mk.injEq]
  omega

/-!

**Exercise 44.4 · A mirror in the calculation.** Show that complex conjugation before and after ST gives the matrix for the reverse semion. Explain how the scalar in the cubic relation changes.

**Solution.** Conjugate the inputs, apply the two sum and difference formulas, and negate the imaginary components again. This changes i to negative i and fixes the real matrix S. The resulting entries are u − iv and u + iv. Conjugating the cubic equation therefore gives the new scalar 1 − i. The listing checks the coordinate change that performs the reflection.
-/

theorem brdConjugate (a b c d : Int) :
    let bar : BrdColumn → BrdColumn :=
      fun (u,v,w,z) => (u,-v,w,-z)
    bar (brdST (bar (a,b,c,d))) = (a+d,b-c,a-d,b+c) := by
  simp only [brdST, Prod.mk.injEq]
  omega

/-!
Each step has recovered information missed by a previous calculation. The fusion coefficients fail to distinguish the four categories on two lines. The twisted associator obstructs the fiber functor. Self-crossings select one of four braidings. Double crossings detect the radical and hence modularity, yet they forget which semion we chose. Finally the twist sum recovers a distinction between the two mirror images.

There is a natural next question. Can the four-line theory be obtained by starting with two lines and asking what it takes for an object to cross every other object coherently? A choice of such crossings for one object at a time leads to the Drinfeld center.
-/

/-!
# 45. Algebras inside a tensor category

Take a subgroup H of a finite group G. Form a graded space with a single basis vector u(h) of degree h for every h in H and no other components. A multiplication that respects degrees has very little freedom. The product of u(g) and u(h) must be a scalar multiple of u(gh). Can we multiply so that every such scalar is nonzero?

The answer depends on the associator. This will give us a way to detect an associator by asking which algebras it permits. The same calculation will later control the possible stabilizers of a simple object in a module category.

## Three maps with prescribed domains

An algebra object consists of an object A, a multiplication m from A ⊗ A to A and a unit η from the tensor unit to A. From (A ⊗ A) ⊗ A to A compare m after m ⊗ id with m after id ⊗ m after the associator α. They must agree. The two composites inserting η before m must be the corresponding unitors. These equations make sense without a braiding. To ask for commutativity we need additional data, for instance a braiding c allowing us to require m c = m.

Work first in the category of G-graded spaces with associator acting on homogeneous triples by the normalized scalar ω(g,h,l) from left parentheses to right parentheses. Take η(1) = u(e). Write u(g)u(h) = μ(g,h)u(gh). The unit laws say μ(e,h) = μ(h,e) = 1. Left multiplication first gives the coefficient μ(g,h)μ(gh,l). The other route begins by paying the associator, so its coefficient is ω(g,h,l)μ(h,l)μ(g,hl). These equations are sufficient since pure basis tensors span the source.

Choose nonzero scalars t(g) with t(e) = 1. Rescaling the basis by u'(g) = t(g)u(g) replaces μ by μ'(g,h) = t(g)t(h)μ(g,h)/t(gh). Both routes acquire the common factor t(g)t(h)t(l)/t(ghl). Thus a change of basis can alter the multiplication table while leaving its associativity defect fixed. With nonzero coefficients the displayed equation requires the restriction of ω to H to be a coboundary. The reciprocal in the formula for a coboundary depends on the convention for its differential.

## The first obstruction

Return to two degrees, written as Booleans. Use true for odd. In the sign sector also use true to encode the scalar −1 and false to encode 1. Products of signs become exclusive or. The only free entry of a normalized sign multiplication is the square of an odd basis vector.
-/

def modSign (s a b : Bool) := a && b && s

def modLaw (w s : Bool) : Prop :=
  ∀ a b c : Bool,
    xor (modSign s a b) (modSign s (xor a b) c) =
    xor (a && b && c && w)
      (xor (modSign s b c) (modSign s a (xor b c)))

/-!

**Theorem 45.1 · A full support test.** For either choice of the odd square sign, this normalized multiplication satisfies associativity exactly when the associator sign on the odd triple is positive.

**Proof.** At three odd inputs the two factors apart from the associator give the same sign on both sides. Cancellation forces the positive associator. Conversely if any input is even the unit laws reduce the two sides to the same product, and at the odd triple the positive sign now gives equality. The enumeration below also checks both possible squares.
-/

theorem algSupport (w s : Bool) : modLaw w s ↔ w = false := by
  unfold modLaw
  cases w <;> cases s <;> decide

/-!
The argument at the odd triple used cancellation of a nonzero scalar. Over the complex numbers the same proof works with an arbitrary nonzero odd square. With zero square we get another algebra in either category. Products of three odd vectors vanish in both associations. On all other triples the associator is trivial and the unit laws apply. The underlying object alone therefore does not tell us whether its multiplication detects the twist.

**Exercise 45.2 · A basis change in signs.** Assign arbitrary signs to the odd basis vector and to its square coefficient. Keep the even basis vector fixed. Show that the new square coefficient equals the old one.

**Solution.** A sign appears twice from the inputs, and the output has degree zero so its basis contributes the positive sign. The two input signs multiply to one. Over the complex numbers an odd rescaling by a square root of −1 would change the square, which explains the importance of the restricted choice here.
-/

theorem algGaugeSign (a s : Bool) : xor a (xor a s) = s := by
  cases a <;> cases s <;> rfl

/-!
## A test for braided commutativity

Consider the ordinary grading associator and the super braiding. On the odd line the self-crossing contributes −1. If the multiplication there is given by the scalar z, the braided commutativity equation reads z = −z. Over a field of characteristic different from two this forces z = 0. In particular the ordinary group algebra with an invertible odd basis element cannot serve as a commutative algebra for this braiding. The integral equation records the same obstruction without a division operation.

**Proposition 45.3 · The sign on a square.** An integer unchanged by negation is zero.

**Proof.** Adding the integer to both sides makes twice that integer zero. Either a strictly positive or a strictly negative integer has a double of the same strict sign. Only zero remains.
-/

theorem algOddSquare (z : Int) (h : z = -z) : z = 0 := by
  omega

/-!

**Exercise 45.4 · A surviving square in characteristic two.** Model addition in the prime field of order two by exclusive or. Show that the additive inverse of every element equals itself, and that this still holds for the nonzero element.

**Solution.** Adding a bit to itself gives zero in both cases. If the bit is one, the only second summand giving zero is one. Thus the equation imposed by the sign is automatic in this field.
-/

theorem algEvenField :
    (∀ x : Bool, xor x x = false) ∧
    (∀ y : Bool, xor true y = false → y = true) := by
  decide

/-!
# 46. Free modules and the unit test

Let A be an algebra object. A right module is an object M with a map r from M ⊗ A to M. The two ways of absorbing two A factors agree after reassociation, and inserting the unit acts as the identity. A morphism of modules intertwines the actions. These equations also define right actions in the category of sets with the cartesian product. Starting in sets makes the role of the unit especially easy to see.

**Figure 46 · The generator.** Insert the unit on the left edge, apply the extension on the top and recover f on the bottom. This checks the restriction of the extended map.

## Finding a map from a free object

The free right module on V is V ⊗ A, with action on its last two factors. The multiplication axiom and the pentagon give the module axiom. One can check this by starting with V,A,A,A in order, reassociating until V is on the outside and comparing the two multiplications of the last three factors. The two paths to each parenthesization agree by coherence. Tensoring with the identity of V then carries the algebra equation to the required equality.

Given f from V to the underlying object of a module M, extend it to r after f ⊗ id. To recover f, insert the unit in the last slot. First check that the extension respects the action. We formalize this calculation for arbitrary right actions on sets. Write m · a for the action on m, and write ab for multiplication, keeping the order of factors fixed.
-/

structure ModAction (R M : Type) where
  mul : R → R → R
  one : R
  act : M → R → M
  left : ∀ a, mul one a = a
  right : ∀ m, act m one = m
  assocAct : ∀ m a b, act (act m a) b = act m (mul a b)

def modExtend {R M V : Type} (d : ModAction R M)
    (f : V → M) (p : V × R) := d.act (f p.1) p.2

def modLinear {R M V : Type} (d : ModAction R M)
    (g : V × R → M) :=
  ∀ v a b, g (v, d.mul a b) = d.act (g (v,a)) b

/-!

**Lemma 46.1 · The action equation.** For every f the extension is equivariant with respect to right multiplication on the second input.

**Proof.** Its value on the pair with second component ab is f(v) acted on by ab. The action equation identifies this with f(v) acted on by a and then by b. The latter is the extended value at the original pair, acted on by b.
-/

theorem algFreeLinear {R M V : Type} (d : ModAction R M)
    (f : V → M) : modLinear d (modExtend d f) := by
  intro v a b
  exact (d.assocAct (f v) a b).symm

/-!

**Theorem 46.2 · Recovering the generator.** Restricting an extension to pairs whose last entry is the unit gives the original function. Extending the restriction of any equivariant map gives back that map.

**Proof.** The first assertion is the right unit law of the action. For the second, decompose a as one times a. Equivariance allows the second factor to act on the output at the unit. This is exactly extension of the restriction.
-/

theorem algFreeInverse {R M V : Type} (d : ModAction R M)
    (f : V → M) (g : V × R → M) (h : modLinear d g) :
    (fun v => modExtend d f (v,d.one)) = f ∧
    modExtend d (fun v => g (v,d.one)) = g := by
  constructor
  · funext v
    exact d.right (f v)
  · funext p
    obtain ⟨v,a⟩ := p
    exact (h v d.one a).symm.trans
      (congrArg (fun b => g (v,b)) (d.left a))

/-!
The record contains only the laws used in the calculation. It omits associativity of multiplication on R. To call the domain a free module over a monoid we also supply the monoid laws. In a tensor category the same inverse calculation is a diagram. Restriction is the composite of the inverse right unitor, id ⊗ η and the given module map. After extending again, slide that module map through the action using equivariance. The adjacent multiplication of η with the free A factor disappears by the left unit law. This argument never inspects an element of an arbitrary object.

**Exercise 46.3 · Agreement on generators.** Suppose two equivariant maps out of the free object agree for all inputs with last component the unit. Prove equality and identify where the action law enters the calculation.

**Solution.** Extend the common restriction. Each map agrees with that extension by the second inverse equation. This direction only uses equivariance and the left unit for multiplication. The action law is needed when starting from an arbitrary function and proving its extension equivariant.
-/

theorem algFreeUnique {R M V : Type} (d : ModAction R M)
    (g k : V × R → M) (h : modLinear d g) (j : modLinear d k)
    (e : ∀ v, g (v,d.one) = k (v,d.one)) : g = k := by
  let f := fun v => g (v,d.one)
  calc
    g = modExtend d f := (algFreeInverse d f g h).2.symm
    _ = modExtend d (fun v => k (v,d.one)) :=
      congrArg (modExtend d) (funext e)
    _ = k := (algFreeInverse d f k j).2

/-!
## Naturality and a first application

Precomposing a generator map with u from W to V changes its extension by precomposition with u ⊗ id. Postcomposing with a module map carries the extension to the extension of the composite by equivariance. These are the two naturality squares for the free and forgetful adjunction. In vector spaces we obtain a useful count. The space of A-linear maps from a free module of rank n to M has dimension n times the dimension of M. Only the n generator images are free choices.

**Exercise 46.4 · Changing the parameter.** Show that the extension of the composite with u agrees pointwise with first changing the free parameter by u.

**Solution.** At a pair with entries w and a both maps apply f to u(w), then act by a. The equality uses no law on the operation.
-/

theorem algFreeNatural {R M V W : Type} (d : ModAction R M)
    (f : V → M) (u : W → V) (w : W) (a : R) :
    modExtend d (f ∘ u) (w,a) = modExtend d f (u w,a) := by
  rfl

/-!
# 47. Sliding a factor across a tensor sign

Let M be a right A-module and N a left A-module. The ordinary tensor M ⊗ N remembers the position of every A action. A balanced map agrees on the two ways of applying the middle A factor of M ⊗ A ⊗ N. The relative tensor M ⊗ₐ N is universal among balanced maps. Our first goal is to build it without guessing a basis.

In vector spaces take the quotient by the span of the differences ma ⊗ n − m ⊗ an. A linear map kills the span precisely when it kills every indicated generator. Its descent sends each coset to the value at any representative, independent of the representative since two choices differ by an element of the span. Conversely every map on the quotient pulls back to a balanced map. Descent and pullback undo one another because the quotient map is onto.

## What changes in an abstract category

Take the coequalizer of the parallel arrows acting on the right of M and on the left of N, inserting the associator where needed. In an abelian category this is the cokernel of their difference. If M has a commuting left action of another algebra B, we want a left B action on the quotient. The composite acting by B before taking the quotient coequalizes the parallel pair after tensoring with B, by commutation. Provided B ⊗ − preserves the coequalizer, we obtain a unique action on the quotient. To check its associativity, precompose both sides with the quotient tensored on the left by B twice. This map is epic under the same preservation assumption and the two composites agree by the original action law.

## The regular module as a test

For the regular right module A and a left module N, the action itself is balanced. It should identify A ⊗ₐ N with N. The inverse sends n to the class of 1 ⊗ n. Write out the universal property in an element model. The next record only asks for the left unit and action equations that occur in this proof.
-/

structure ModLeft (R N : Type) where
  mul : R → R → R
  one : R
  act : R → N → N
  left : ∀ a, mul one a = a
  unit : ∀ n, act one n = n
  law : ∀ a b n, act (mul a b) n = act a (act b n)

def modBalanced {R N T : Type} (d : ModLeft R N)
    (b : R → N → T) :=
  ∀ a c n, b (d.mul a c) n = b a (d.act c n)

/-!

**Proposition 47.1 · A universal balanced map.** The action in the record is balanced, and every balanced function b is obtained by following the action with the function n sent to b at the unit and n.

**Proof.** The first assertion reads off the action law. Write the first input as the unit multiplied by that input and slide the latter across. This evaluates the function at the unit and the action of the original input on n.
-/

theorem algBalance {R N T : Type} (d : ModLeft R N)
    (b : R → N → T) (h : modBalanced d b) :
    modBalanced d d.act ∧ ∀ a n, b a n = b d.one (d.act a n) := by
  refine ⟨d.law, ?_⟩
  intro a n
  have e := h d.one a n
  rw [d.left] at e
  exact e

/-!

**Exercise 47.2 · Uniqueness without surjectivity machinery.** If two functions on N agree after the action, prove they coincide.

**Solution.** Evaluate the agreement with acting element one. This gives equality on every input because the unit acts as the identity. Categorically the action has a section obtained by inserting the unit.
-/

theorem algBalanceUnique {R N T : Type} (d : ModLeft R N)
    (f g : N → T) (h : ∀ a n, f (d.act a n) = g (d.act a n)) :
    f = g := by
  funext n
  simpa only [d.unit] using h d.one n

/-!
## A quotient that kills everything

Let A be the product algebra k × k with idempotents p and q projecting onto the two coordinates. Take M = k acted on by the first projection and N = k acted on by the second. For any pure tensor, insert p on the right of m, where it acts as identity. Slide it to the left of n, where it acts by zero. Every generator is killed. Both input modules are one dimensional, while their relative tensor is zero.

With the same projection on both sides the ordinary product of the two scalars is balanced and sends the tensor of the two generators to one. The quotient then has dimension one since its source does. More generally the decomposition by p and q gives precisely the direct sum of the two matching tensor products. Indeed the mixed summands vanish by sliding, and each matching summand has an inverse projection on the quotient induced by the balanced map sending a pair to the tensor of the projected vectors. Inclusions and projections compose to the two identities by orthogonality and p + q = 1.

**Lemma 47.3 · A disappearing component.** Let a map b be balanced at one particular operator. If that operator acts as identity on the left input and as a fixed zero on every right input, and b vanishes there, then b vanishes everywhere.

**Proof.** Replace the left input by its image under the operator. Apply the sliding equation once and replace the right image by zero. The assumed vanishing gives the result.
-/

theorem algVanish {M N T : Type} (p : M → M) (q : N → N)
    (b : M → N → T) (z : N) (o : T)
    (h : ∀ m n, b (p m) n = b m (q n))
    (l : ∀ m, p m = m) (r : ∀ n, q n = z)
    (v : ∀ m, b m z = o) (m : M) (n : N) : b m n = o := by
  rw [← l m, h, r, v]

/-!

**Exercise 47.4 · Dimension lost in balancing.** The p and q parts of M have dimensions a and b, and those of N have dimensions c and d. Express the ordinary dimension as the surviving dimension plus the dimension lost.

**Solution.** Distribute the two sums. The diagonal terms ac and bd count the matching components, and the other two products count exactly the mixed terms killed by sliding. Reorder the four summands.
-/

theorem algBalanceCount (a b c d : Nat) :
    (a+b)*(c+d) = (a*c+b*d) + (a*d+b*c) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-!
# 48. When a category acts on another

A representation of a ring turns elements into endomorphisms. A left module category over C turns objects of C into endofunctors. The word action hides a change in dimension. A product of elements used to prescribe an equality of functions. Now we must specify a natural isomorphism and explain how three successive actions fit together.

Write X ▷ M for the action of X on M. Take a bilinear functor from C × M to M in the linear setting, where the letter M also names the module category when there is no danger of confusion. Choose isomorphisms

a(X,Y,M) from (X ⊗ Y) ▷ M to X ▷ (Y ▷ M),

and unit isomorphisms from I ▷ M to M. Start with ((X ⊗ Y) ⊗ Z) ▷ M. One route expands the outer action and then the inner action of X ⊗ Y. The other reassociates the three factors in C, expands the resulting outer action, and then expands Y ⊗ Z inside. The two composites must agree. Similarly absorbing the unit in C must agree with expanding the action and absorbing the unit in the module category. We require all these comparisons to be natural.

The regular example uses tensoring in C itself. Another example consists of right A-modules in C, with X acting by tensoring on the left. Reassociate to reach the A factor on the right. The module equations checked in Chapter 46 show that we still have a module, and naturality and the pentagon make the comparison maps A-linear.

## When every acting simple is invertible

Suppose C is the category of G-graded vector spaces and S is a finite left G-set. Take S-graded spaces as the module category. The simple line of degree g takes the line at s to the line at gs. For general objects, sum the tensors X(g) ⊗ M(s) over pairs with gs equal to the desired output label. A comparison between successive actions is the ordinary vector space associator on each summand, since (gh)s = g(hs). The pentagon follows by testing each summand separately.

Conversely an invertible simple acts on any nonzero finite semisimple module category by an equivalence, with inverse the action of its inverse object. An equivalence preserves simplicity because a proper nonzero subobject could be transported back to a proper nonzero subobject. Thus we recover a permutation action on the simple classes. We have not recovered its comparison maps.
-/

structure ModPerm (G S : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  move : G → S → S
  unit : ∀ s, move one s = s
  step : ∀ g h s, move (mul g h) s = move g (move h s)
  cancel : ∀ g, mul (inv g) g = one
  cancelR : ∀ g, mul g (inv g) = one

/-!

**Lemma 48.1 · Bringing a label back.** Under the given product, inverse and action equations, moving by g and then its inverse fixes every label. The other order also fixes every label.

**Proof.** Combine the two successive movements into the action of their product. In either order the product is one, and the unit action fixes the starting label.
-/

theorem algUndo {G S : Type} (d : ModPerm G S) (g : G) (s : S) :
    d.move (d.inv g) (d.move g s) = s ∧
    d.move g (d.move (d.inv g) s) = s := by
  constructor
  · rw [← d.step, d.cancel, d.unit]
  · rw [← d.step, d.cancelR, d.unit]

/-!

**Exercise 48.2 · Avoiding a choice of inverse permutation.** Prove that two labels with equal images under the same action already agree.

**Solution.** Apply the action of the inverse element to the equality. Undoing each composite gives the desired equality. No finiteness assumption on the label set is involved.
-/

theorem algMoveInjective {G S : Type} (d : ModPerm G S)
    (g : G) (s t : S) (h : d.move g s = d.move g t) : s = t := by
  exact (algUndo d g s).1.symm.trans
    ((congrArg (d.move (d.inv g)) h).trans (algUndo d g t).1)

/-!
## Decomposing a module category

Call two labels related if a single movement takes one to the other. The equivalence classes are the orbits. The full additive subcategory spanned by the simples of any one orbit is stable under C, since the simple acting objects stay in that orbit and the action distributes over sums. Different orbit subcategories have no arrows between them except zero. Every object decomposes accordingly, and the comparisons preserve the decomposition since they are maps between objects of the appropriate subcategory.

Conversely, in a direct sum decomposition into two nonzero module categories, each simple lies in exactly one summand. The two sets of simples would be disjoint nonempty unions of orbits. Hence in this setting indecomposability is equivalent to transitivity. This argument applies with a scalar twist on the associator too, provided the module category already exists.

-/

def modOrbit {G S : Type} (d : ModPerm G S) (s t : S) :=
  ∃ g, d.move g s = t

/-!

**Proposition 48.3 · The orbit relation.** The relation given by existence of a movement is reflexive, symmetric and transitive.

**Proof.** Use the unit for reflexivity. For symmetry take the inverse of a witnessing movement. For transitivity multiply the second witness on the left of the first. This order matters for a left action.
-/

theorem algOrbits {G S : Type} (d : ModPerm G S) :
    Equivalence (modOrbit d) := by
  constructor
  · intro s
    exact ⟨d.one, d.unit s⟩
  · rintro s _ ⟨g,rfl⟩
    exact ⟨d.inv g, (algUndo d g s).1⟩
  · rintro s _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨d.mul h g, d.step h g s⟩

/-!

**Exercise 48.4 · A test for a proposed splitting.** Suppose every label occurs in the orbit of a fixed label s. A coloring is unchanged by each movement. What color can any label have?

**Solution.** Write the label as a movement of s. Its color is therefore the color of s. Taking two colors would have detected the two summands in a proposed splitting.
-/

theorem algOrbitColor {G S T : Type} (d : ModPerm G S) (s : S)
    (h : ∀ t, modOrbit d s t) (f : S → T)
    (inv : ∀ g x, f (d.move g x) = f x) (t : S) : f t = f s := by
  obtain ⟨g,e⟩ := h t
  rw [← e, inv]

/-!
# 49. A scalar at a stabilizer

Suppose the action on simple labels is transitive. Pick a label s and let H consist of movements fixing s. Any label is gs for some g. The choices g and k give the same label precisely when the element k inverse times g fixes s. Thus the labels are the left cosets gH. Replacing s by ts conjugates H by t. These facts identify the underlying permutation action. Now we have to pay attention to the comparisons.

**Figure 49 · Changing the comparison.** Acting by the odd line interchanges the labels. For the twisted associator the sign of the comparison of two odd actions must change on each trip across.

**Lemma 49.1 · Comparing representatives.** For two movements g and k, equality of the images of s is equivalent to the action of the inverse of k times g fixing s.

**Proof.** Expand the action of the product. In one direction replace the image under g by the image under k and cancel. In the other direction apply k and use the other cancellation.
-/

theorem algRepresentatives {G S : Type} (d : ModPerm G S)
    (g k : G) (s : S) :
    d.move g s = d.move k s ↔
    d.move (d.mul (d.inv k) g) s = s := by
  rw [d.step]
  constructor
  · intro h
    rw [h, (algUndo d k s).1]
  · intro h
    exact (algUndo d k (d.move g s)).2.symm.trans
      (congrArg (d.move k) h)

/-!
## Write the module pentagon on one line

Choose representatives M(s) for all simple objects and isomorphisms from g ▷ M(s) to M(gs). Normalize the isomorphisms at the unit. After these identifications the comparison a(g,h,s) is a nonzero scalar, since simple endomorphisms over our algebraically closed field are scalar. With the direction of Chapter 48 the two routes give

a(gh,l,s) a(g,h,ls) = ω(g,h,l) a(g,hl,s) a(h,l,s).

On restricting g,h,l to H, the moving label ls is s. Take μ(g,h) = a(g,h,s) on H. The displayed relation is exactly the multiplication constraint of Chapter 45, so it forces triviality of the cohomology class of the restriction of ω. In particular every stabilizer must pass a test that depends on the associator.

Consider now the nontrivial sign associator on the two-element group. A transitive one-label module category would force that sign to be trivial at three odd inputs by cancellation. A two-label action exchanging the two labels does exist. Use the regular module category with the given associator. The moving argument in a(g,h,ls) is what makes this possible.

For an involution t on labels, let b(s) encode the sign of a(odd,odd,s). Normalization reduces the odd triple equation to b(t s) = 1 + b(s) modulo two. All triples containing the identity already satisfy the equation. Thus a proposed sign system must alternate along every edge of the involution.
-/

def modAlternates {S : Type} (t : S → S) (b : S → Bool) :=
  ∀ s, b (t s) = !(b s)

/-!

**Proposition 49.2 · A forbidden stabilizer.** If a sign system alternates, the movement has no fixed point.

**Proof.** At a fixed point the value would equal its own opposite. Inspecting the two possible values rules this out. The scalar calculation above explains why allowing complex coefficients cannot rescue a fixed point either.
-/

theorem algNoFixed {S : Type} (t : S → S) (b : S → Bool)
    (h : modAlternates t b) (s : S) : t s ≠ s := by
  intro e
  have k := h s
  rw [e] at k
  cases e' : b s <;> simp [e'] at k

/-!

**Exercise 49.3 · The regular comparison.** On the two labels exchanged by negation take the comparison bit equal to the label itself. Check the alternating equation and determine all its solutions.

**Solution.** The chosen bit changes when the label changes. Conversely the value on false determines the value on true as its opposite. If the first value is false one gets the identity, and if it is true one gets negation.
-/

theorem algTwoChoices :
    modAlternates Bool.not id ∧
    ∀ b : Bool → Bool, modAlternates Bool.not b →
      b = id ∨ b = Bool.not := by
  refine ⟨fun _ => rfl, ?_⟩
  intro b h
  have e : b true = !(b false) := h false
  cases f : b false
  · left
    funext s
    cases s <;> simp [e,f]
  · right
    funext s
    cases s <;> simp [e,f]

/-!
## Two solutions can be equivalent

Rescale the identification of the odd action at s by a sign p(s). Comparing the two odd actions with the identity action inserts p(s) and p(ts). Signs are their own inverses, so the new comparison bit is b(s) + p(s) + p(ts). Choose a different sign on the two labels. This interchanges the two solutions just found. Counting solutions of a coherence equation before dividing by changes of coordinates can overcount module categories.

**Exercise 49.4 · The rescaling.** Verify that the choice p(s) = s takes the identity comparison bit to its opposite at every label.

**Solution.** The first two copies of the label cancel, leaving the value of p at the exchanged label. The result is negation.
-/

theorem algRephase (s : Bool) : xor s (xor s (!s)) = !s := by
  cases s <;> rfl

/-!
# 50. Internal endomorphisms

In the module category of vector spaces the endomorphisms of a vector space M form an algebra. What replaces that algebra when objects X of a tensor category act on M? We must decide first what a family of endomorphisms indexed by X should mean. The action suggests an answer. It should be a map from X ▷ M to M.

## Building a representing object

Suppose C is a fusion category over the complex numbers acting linearly on a finite semisimple category. Fix M and N. The internal Hom from M to N is an object B representing the contravariant functor sending X to Hom(X ▷ M,N). This means there are natural linear bijections between Hom(X,B) and those spaces. We can build B explicitly. For each simple U take as many copies of U as the dimension of Hom(U ▷ M,N). More canonically, take the sum over U of U weighted by that vector space. Weighting an object by a vector space V means taking a direct sum of copies indexed by a basis of V, with changes of basis acting by the corresponding scalar matrices.

For a simple test object X, maps to this sum see just the X summand, where the endomorphisms of X are scalars. The resulting bijection sends a map into B to evaluation on M. For an arbitrary X use its natural decomposition as the sum of simple U weighted by Hom(U,X). Indeed the evaluation map from that sum to X induces an isomorphism on maps out of each simple, hence is an isomorphism by semisimplicity. On each multiplicity space the bijection is ordinary composition with a linear map. This proves naturality, including maps mixing several copies of the same simple.

Take N = M. The identity of B corresponds to an evaluation ε from B ▷ M to M. Define multiplication on B as the arrow corresponding to evaluating twice, first the inner B and then the outer B. Define the unit by the unitor of the action. To prove associativity, test the two resulting arrows on M by evaluation. They both evaluate three times in the same order, with matching reassociations by the module pentagon. The representing bijection is injective, giving equality. The unit laws follow in the same way by evaluating once.

## Recovering a subgroup algebra

In the ordinary permutation module of Chapter 48, take M to be the simple at s. The degree g of its internal end has dimension one if gs = s and zero otherwise. Evaluation for a stabilizing degree identifies the corresponding basis action with the identity at s. Multiplication therefore sends the pair indexed by g,h to the basis element at gh. We have recovered the subgroup algebra as a graded object, using only an action and a chosen simple.

**Lemma 50.1 · Closing the support.** For the permutation data of Chapter 48 the set of movements fixing s contains the unit, is closed under multiplication and is closed under taking inverses.

**Proof.** The first claim is the unit equation. For a product apply the second movement first and use both fixed point equations. For an inverse insert the original movement, which fixes the label, and cancel the pair.
-/

theorem algEndSupport {G S : Type} (d : ModPerm G S) (s : S) :
    d.move d.one s = s ∧
    (∀ g h, d.move g s = s → d.move h s = s →
      d.move (d.mul g h) s = s) ∧
    (∀ g, d.move g s = s → d.move (d.inv g) s = s) := by
  refine ⟨d.unit s, ?_, ?_⟩
  · intro g h p q
    rw [d.step, q, p]
  · intro g p
    have h := (algUndo d g s).1
    rwa [p] at h

/-!
To see why evaluation suffices, look at a family of operations indexed by B. Suppose every operation is determined by its effect on all inputs and multiplication is characterized by acting successively. In sets this is a faithful action. In the abstract argument we instead test arrows out of every X by the representing bijection.
-/

structure ModEval (B M : Type) where
  app : B → M → M
  mul : B → B → B
  one : B
  test : ∀ b c, (∀ m, app b m = app c m) → b = c
  compose : ∀ b c m, app (mul b c) m = app b (app c m)
  identity : ∀ m, app one m = m

/-!

**Theorem 50.2 · Associativity detected by evaluation.** In the faithful action model the specified multiplication is associative.

**Proof.** Test on an arbitrary input m. Expand the outer multiplication and the remaining inner one on each side. Both expressions apply the third operation first, then the second and finally the first. Faithfulness reflects equality.
-/

theorem algEndAssoc {B M : Type} (d : ModEval B M) (a b c : B) :
    d.mul (d.mul a b) c = d.mul a (d.mul b c) := by
  apply d.test
  intro m
  simp only [d.compose]

/-!

**Exercise 50.3 · The unit detected by evaluation.** Derive the left and right unit equations without assuming any multiplication law on B.

**Solution.** On each input the extra application of the distinguished operation leaves the value unchanged. When it appears on the right this happens before the application of b. On the left it happens afterward.
-/

theorem algEndUnit {B M : Type} (d : ModEval B M) (b : B) :
    d.mul d.one b = b ∧ d.mul b d.one = b := by
  constructor <;> apply d.test <;> intro m <;>
    simp only [d.compose, d.identity]

/-!

**Exercise 50.4 · A missing hypothesis.** Let two possible labels act on a single point. Find a multiplication for which the action respects products but associativity fails.

**Solution.** Put the product of a and b equal to the opposite of a. On the singleton every operation agrees with every other, so successive evaluation always gives the required value. A left associated triple returns the first input, and a right associated one returns its opposite. This example isolates the need for injectivity in the associativity proof.
-/

theorem algEndFailure :
    let act := fun (_ : Bool) (_ : Unit) => ()
    let mul := fun (a _ : Bool) => !a
    (∀ a b m, act (mul a b) m = act a (act b m)) ∧
    mul (mul false false) false ≠ mul false (mul false false) := by
  exact ⟨fun _ _ _ => rfl, by decide⟩

/-!
# 51. Why composition reverses the product

Which endofunctors of a left module category remember the action? Equip a functor F with natural isomorphisms from F(X ▷ M) to X ▷ F(M). For two acting objects require that moving both past F together agrees with moving them one at a time, using the module comparisons on source and target. Require the analogous compatibility with the unit. A natural transformation between such functors must commute with these isomorphisms. Composition of module functors gives a monoidal category of endomorphisms. We take F ⊗ G to mean F after G.

**Figure 51 · Appending a fixed factor.** Moving vertically multiplies by y on the left. The two routes to the last corner are equal by associativity.

## Evaluation at the unit

Apply this construction to the regular left module C. If V = F(I), then F(X) is naturally isomorphic to X ⊗ V. Indeed insert a right unit at X, apply F, and use its module comparison. The coherence equation for F says exactly that this is an isomorphism of module functors, since evaluating it on X ⊗ Y amounts to moving the two factors past F. Conversely right tensoring by any V has the required comparisons by associativity. Transformations between right tensorings are determined by their value on I. The square comparing the action by X at I forces each component to be id on X tensored with that value, and every such family is compatible by naturality of reassociation.

Write R(V) for right tensoring. Applying R(W) first appends W. Then R(V) appends V. Consequently R(V) after R(W) corresponds to W ⊗ V. The comparison is the associator, and its compatibility with a third composition is the pentagon. We have obtained a tensor equivalence with the category whose tensor order is reversed. The direction of its arrows stays unchanged.

In the following calculation an operation represents multiplication of labels. The commuting condition on a function f is f(xy) = x f(y).
-/

structure ModProduct (T : Type) where
  op : T → T → T
  e : T
  l : ∀ x, op e x = x
  r : ∀ x, op x e = x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)

def modRight {T : Type} (d : ModProduct T) (v x : T) :=
  d.op x v

/-!

**Theorem 51.1 · The commutant of left multiplication.** A function commuting with all left translations is right multiplication by its value at the unit. Conversely right multiplication by any element commutes with all left translations.

**Proof.** Write x as x times the unit inside f. Pull x out using the commuting condition. For the converse the required equality is associativity with the fixed element in the last slot.
-/

theorem algRegular {T : Type} (d : ModProduct T) (f : T → T) :
    (∀ x y, f (d.op x y) = d.op x (f y)) ↔
    f = modRight d (f d.e) := by
  constructor
  · intro h
    funext x
    have k := h x d.e
    rw [d.r] at k
    exact k
  · intro h x y
    conv => lhs; rw [h]
    conv => rhs; rw [h]
    exact d.assoc x y (f d.e)

/-!

**Proposition 51.2 · Reversed order.** Right multiplication by v after right multiplication by w is right multiplication by the product wv.

**Proof.** Evaluate both sides on x. The composite gives (xw)v, which is x(wv) by associativity.
-/

theorem algReverse {T : Type} (d : ModProduct T) (v w : T) :
    modRight d v ∘ modRight d w = modRight d (d.op w v) := by
  funext x
  exact d.assoc x w v

/-!

**Exercise 51.3 · No two representatives.** Show that equality of two right translations forces their labels to agree.

**Solution.** Evaluate the equality of functions at the unit. On each side the left unit equation recovers the translating element.
-/

theorem algFaithful {T : Type} (d : ModProduct T) (v w : T)
    (h : modRight d v = modRight d w) : v = w := by
  have k := congrFun h d.e
  simpa only [modRight, d.l] using k

/-!

**Exercise 51.4 · Exposing a reversal.** Give two functions on a two-element set whose products by composition disagree in the two orders. What will right translation by these functions do to the identity function?

**Solution.** Choose negation and the constant false function. Negation after the constant returns true, while the opposite order returns false. Right translations on the monoid of functions send the identity under the two successive translations to exactly these two products in reversed order.
-/

theorem algOrderWitness :
    let n := Bool.not
    let k := fun _ : Bool => false
    n ∘ k ≠ k ∘ n := by
  intro n k h
  have e := congrFun h false
  cases e

/-!
# 52. A module with just one simple

Take C to be the category of G-graded vector spaces with trivial associator on simple labels. Forgetting the grading gives an action on ordinary vector spaces. This module category has one simple class. Every group element acts on that class by the identity permutation. Do the module endofunctors see anything of the group?

## Extracting a representation

Let F be a linear module endofunctor of finite dimensional vector spaces over k. Set W = F(k). There is a natural isomorphism from V ⊗ W to F(V). Send v ⊗ w to F(iᵥ)(w), where iᵥ takes 1 to v. This is bilinear by linearity of F. In a basis of V the map identifies the two sides with the same direct sum of copies of W because F preserves finite direct sums. The definition itself uses no basis.

On a simple graded line g, the module comparison is consequently an automorphism ρ(g) of W. Naturality in V forces the entire comparison for that line to be the identity on V tensored with this automorphism. Start with F applied to g acting on h acting on V. Moving g past F applies ρ(g) first, then moving h past F applies ρ(h). Comparing with the single movement gives

ρ(gh) = ρ(h)ρ(g).

So W carries a right action. To obtain a left representation use g sent to ρ(g⁻¹). Conversely given a right action, build the comparison on the homogeneous summand of degree g by applying ρ(g) to W. The multiplication law is exactly the coherence diagram there. Additivity gives it on every object. The unit comparison comes from ρ(e) = id. Natural transformations correspond to linear maps on W commuting with every ρ(g), by the same evaluation at k.

Composition of the functors indexed by W and U acts by tensoring on the right first with U and then with W. The resulting comparison acts diagonally on U ⊗ W. The ordinary flip is an intertwiner and changes this to W ⊗ U. Its coherence is checked on pure tensors by following the order of the three entries. Thus the dual category for this module is tensor equivalent to Rep(G). Compare with the regular module of Chapter 51. For a nonabelian group the two answers can even have different numbers of simple classes.

## Checking the order of the maps
-/

structure ModRightAction (G W : Type) where
  mul : G → G → G
  inv : G → G
  rev : ∀ g h, inv (mul g h) = mul (inv h) (inv g)
  rho : G → W → W
  law : ∀ g h w, rho (mul g h) w = rho h (rho g w)

/-!

**Proposition 52.1 · Conversion by inversion.** Define the new operator at g to be the old operator at its inverse. Under the indicated two reversal laws the new operators respect left multiplication order.

**Proof.** The inverse of a product has its two inverse factors in the opposite order. The right action reverses that order once more. What remains is the operator at the inverse of g applied after the one at the inverse of h.
-/

theorem algLeftOrder {G W : Type} (d : ModRightAction G W)
    (g h : G) (w : W) :
    d.rho (d.inv (d.mul g h)) w =
      d.rho (d.inv g) (d.rho (d.inv h) w) := by
  rw [d.rev, d.law]

/-!

**Exercise 52.2 · The diagonal comparison.** Give a pair of labels the simultaneous right action on its two components. Assuming both actions obey the right action equation for the same product, prove the equation on pairs.

**Solution.** Project to each component. The two routes agree in the first by the first action equation and in the second by the second equation. These projections determine the pair. In the linear construction the corresponding check is on pure tensors, which span.
-/

theorem algDiagonal {G W U : Type} (m : G → G → G)
    (r : G → W → W) (s : G → U → U)
    (hr : ∀ g h w, r (m g h) w = r h (r g w))
    (hs : ∀ g h u, s (m g h) u = s h (s g u))
    (g h : G) (p : W × U) :
    let t := fun a (q : W × U) => (r a q.1, s a q.2)
    t (m g h) p = t h (t g p) := by
  dsimp
  rw [hr, hs]

/-!
## Recovering an intertwiner from one component

Let η be a transformation of the underlying tensoring functors. Apply naturality to iᵥ. The value of η at v ⊗ w must be v ⊗ ηₖ(w), identifying k ⊗ W with W. The module square on a simple line imposes ηₖ ρ(g) = σ(g) ηₖ. For a quick independent check consider right actions on sets and their products with a fixed input. Test naturality by maps out of a singleton.

**Lemma 52.3 · One component suffices.** Suppose a map on pairs takes every pair formed from x and w to the pair formed from x and the second output of a fixed component at the singleton and w. Two maps satisfying this common requirement are equal.

**Proof.** Decompose the input pair and use the two specified values at its entries. The same singleton component occurs in each expression.
-/

theorem algAtPoint {V W U : Type} (f g : V × W → V × U)
    (e : Unit × W → Unit × U)
    (hf : ∀ v w, f (v,w) = (v,(e ((),w)).2))
    (hg : ∀ v w, g (v,w) = (v,(e ((),w)).2)) : f = g := by
  funext p
  exact (hf p.1 p.2).trans (hg p.1 p.2).symm

/-!

**Exercise 52.4 · Distinguishing the two duals.** Over the complex numbers use Chapter 25 and the symmetric group on three letters to compare the ranks of the two dual categories, and check their sums of squared ordinary dimensions.

**Solution.** The regular module gives six simple lines, one per element. The one-simple module gives the trivial, sign and plane representations of dimensions one, one and two. There are only three of these but the squares sum to six. The computation checks both numerical comparisons. The different ranks preclude an equivalence of the two semisimple categories.
-/

theorem algRankWitness :
    (6 : Nat) ≠ 3 ∧ 6 * 1^2 = 1^2 + 1^2 + 2^2 := by
  decide

/-!
# 53. The Drinfeld center

A ring element is central when it commutes with every test element. For a tensor category, asking whether X ⊗ Z and Z ⊗ X are isomorphic for every X loses the choice of those isomorphisms. Can we make all the choices at once, in a way that respects every arrow and the product of two tests?

**Figure 53 · Naturality of a half-braiding.** For an arrow f from X to Y move the test object past Z. The result is independent of which side of the crossing carries f.

## Fixing a direction

Use the convention that the test object enters on the left. A central object consists of Z together with a natural family γ(X) of isomorphisms from X ⊗ Z to Z ⊗ X. Crossing the unit is the canonical identification via the unitors. To compute γ(X ⊗ Y), start with X,Y,Z. Move Y across Z, then move X across Z. The composite must be the prescribed crossing of the product. Insert canonical associators between moves. This rule is called the half-braiding equation.

A central morphism from (Z,γ) to (W,δ) is a map f from Z to W for which δ(X) after id ⊗ f equals f ⊗ id after γ(X). Identities satisfy the condition. For a composite paste the two commuting squares along their common crossing. These objects and maps form the Drinfeld center, written Z(C).

In a braided category a possible half-braiding is γ(X) = c(X,Z). Another is the inverse of c(Z,X). The hexagons give the half-braiding equations. Equality of these two choices for every X says exactly that Z is transparent. Even when one braiding is already available, computing the center is a new problem.

## Tensoring and crossing in the center

To cross X past a product Z ⊗ W, use the crossing of Z first and then that of W. For two tests X and Y there are two orders to compare. Starting with X,Y,Z,W the common first crossing moves Y past Z. Now X can cross Z and Y can cross W independently. The interchange law swaps those two moves. Finally X crosses W. This proves the product half-braiding equation. Applying the same rule to three central objects crosses their factors in order, in either parenthesization, so the associator of C is a central map. Unit compatibility follows by crossing the unit.

For central Z and W, define their braiding from Z ⊗ W to W ⊗ Z using the half-braiding of W evaluated at Z. To check it is central, move a third test X past Z,W. Naturality of the half-braiding of W at the arrow γ(X) from X ⊗ Z to Z ⊗ X compares the two orders. Expanding the crossings of products in this naturality square yields exactly the required central morphism square. The two hexagons now express the half-braiding equation and the product construction. This proves braidedness without a presupposed braiding on C.

## Testing a crossing on one object

A simple model lets the movement of the test x change the label z to r(x,z). For ordinary cartesian products these are just functions on labels. In the next chapter we impose the degree condition that turns this calculation into a description of the center of graded vector spaces.
-/

def ctrSlide {T S : Type} (r : T → S → S) (p : T × S) :=
  (r p.1 p.2,p.1)

/-!

**Lemma 53.1 · Two consecutive tests.** Suppose a product of tests acts by composition. Moving the second test and then the first has the same effect on the label as moving the product.

**Proof.** The inner crossing returns the label changed by the second test. This becomes the input of the outer crossing. The assumed multiplication equation identifies the resulting label with the action of the product.
-/

theorem ctrCombined {T S : Type} (op : T → T → T) (r : T → S → S)
    (law : ∀ x y z, r (op x y) z = r x (r y z)) (x y : T) (z : S) :
    (ctrSlide r (x,(ctrSlide r (y,z)).1)).1 =
      (ctrSlide r (op x y,z)).1 := by
  exact (law x y z).symm

/-!

**Exercise 53.2 · Which arrows are central?** For two such families show that a function on labels is equivariant precisely when changing the label before sliding is the same as changing it afterward.

**Solution.** At a pair consisting of a test and a label both routes return the same test. Equating the first components gives equivariance. Conversely equivariance identifies those components, so the pairs agree.
-/

theorem ctrSquares {T S U : Type} (r : T → S → S)
    (q : T → U → U) (f : S → U) :
    (∀ x z, f (r x z) = q x (f z)) ↔
    (∀ x z, pairMap f id (ctrSlide r (x,z)) =
      ctrSlide q (x,f z)) := by
  constructor
  · intro h x z
    exact congrArg (fun a => (a,x)) (h x z)
  · intro h x z
    exact congrArg Prod.fst (h x z)

/-!

**Proposition 53.3 · Composition of central maps.** If two functions intertwine the corresponding tests in succession, their composite intertwines the first and the last.

**Proof.** Move the first function through the test to obtain the middle action. Move the second through that action. The test is now on the outside, acting on the composite output.
-/

theorem ctrPasting {T S U V : Type} (r : T → S → S)
    (q : T → U → U) (p : T → V → V) (f : S → U) (g : U → V)
    (a : ∀ x z, f (r x z) = q x (f z))
    (b : ∀ x z, g (q x z) = p x (g z)) (x : T) (z : S) :
    (g ∘ f) (r x z) = p x ((g ∘ f) z) := by
  simp only [Function.comp_apply, a, b]

/-!

**Exercise 53.4 · A map that forgets too much.** Use a single test that flips the Boolean label. Does the constant false function commute with this test?

**Solution.** On false, changing the label after the test yields false. Applying the test after the constant map yields true. Thus the underlying function fails the intertwining test.
-/

theorem ctrBadMap :
    ¬ ∀ z : Bool, (fun _ : Bool => false) (!z) =
      !((fun _ : Bool => false) z) := by
  intro h
  cases h false

/-!
# 54. Conjugation forced by a crossing

Take C to be finite dimensional G-graded complex vector spaces for a finite group G, with the ordinary associator. Write L(g) for a line of degree g. Given a central object Z, send a vector v of degree h through the crossing with L(g). After choosing the basis of the line, write the result as ρ(g)v tensored with that basis vector. If its new degree is u, conservation of total degree reads gh = ug.

Multiplying on the right by the inverse of g forces u = ghg⁻¹. The half-braiding on L(g) and L(k) gives ρ(gk) = ρ(g)ρ(k), in this order because the nearest line moves first. The unit crossing gives the identity operator. We have obtained a graded space together with a left group action transporting each degree to its conjugate.

**Figure 54 · Conjugation and grading.** Multiply h by k on the left side of the square, then conjugate. On the other route the second factor must also be conjugated.

Conversely start with such a space and action. For homogeneous x of degree g, send x ⊗ v to ρ(g)v ⊗ x, extending by linearity and direct sums. The degree equation ensures this is graded. Inverting ρ(g) on the component indexed by x gives the inverse. Graded maps preserve the degree of x and commute with this formula. The action law proves the half-braiding condition on homogeneous tensors and therefore everywhere.

To check that we have recovered the whole crossing from the lines, apply naturality to each map L(g) → X taking its chosen basis vector to a homogeneous x. Such x span X. The condition for an arrow is precisely that it preserve degrees and intertwine the action. Products have diagonal action by the product rule for crossings. This constructs the equivalence directly. The data are also known as a Yetter–Drinfeld module for the group algebra, with the grading interpreted as a coaction.

## The group calculation in isolation

We will use a small group record to keep track of the order of products without assuming commutativity. The formal claims below take place in that record. The linear extensions by spans were justified above.
-/

structure CtrGroup (G : Type) extends ModProduct G where
  inv : G → G
  li : ∀ g, op (inv g) g = e
  ri : ∀ g, op g (inv g) = e

def ctrConj {G : Type} (d : CtrGroup G) (g h : G) :=
  d.op (d.op g h) (d.inv g)

/-!

**Theorem 54.1 · Forced output degree.** In any group, gh = ug holds exactly when u is the conjugate of h by g.

**Proof.** In the forward direction append the inverse of g and cancel the adjacent factors on the right. For the reverse direction substitute the conjugate into ug. Reassociate the final inverse and g into a product and cancel.
-/

theorem ctrForced {G : Type} (d : CtrGroup G) (g h u : G) :
    d.op g h = d.op u g ↔ u = ctrConj d g h := by
  unfold ctrConj
  constructor
  · intro k
    rw [k, d.assoc, d.ri, d.r]
  · intro k
    rw [k, d.assoc (d.op g h), d.li, d.r]

/-!
The degree equation suggests an efficient way of proving identities. To show two proposed output labels agree, append the test on the right and reduce both answers to the incoming total degree. Then use uniqueness from the preceding theorem.

**Lemma 54.2 · Conjugation respects products.** The conjugate of hk by g is the product of the two conjugates by g.

**Proof.** Move g through h, leaving its conjugate to the left. Move the same g through k. The total product is unchanged. Uniqueness identifies the new left factor with the conjugate of hk.
-/

theorem ctrMult {G : Type} (d : CtrGroup G) (g h k : G) :
    ctrConj d g (d.op h k) =
      d.op (ctrConj d g h) (ctrConj d g k) := by
  symm
  apply (ctrForced d g (d.op h k) _).mp
  rw [← d.assoc, (ctrForced d g h _).mpr rfl,
    d.assoc, (ctrForced d g k _).mpr rfl, d.assoc]

/-!

**Exercise 54.3 · Two crossing labels.** Prove that conjugating first by k and then by g gives conjugation by gk. Avoid using a formula for the inverse of a product.

**Solution.** Start with (gk)h. Move k through h and then g through the resulting conjugate. Reassociate to recover gk on the right. This exhibits the composite conjugate as the unique output for the product test.
-/

theorem ctrActionLaw {G : Type} (d : CtrGroup G) (g k h : G) :
    ctrConj d g (ctrConj d k h) = ctrConj d (d.op g k) h := by
  apply (ctrForced d (d.op g k) h _).mp
  rw [d.assoc, (ctrForced d k h _).mpr rfl, ← d.assoc,
    (ctrForced d g (ctrConj d k h) _).mpr rfl, d.assoc]

/-!

**Exercise 54.4 · The stabilizer of a degree.** Show that g fixes h under conjugation exactly when g commutes with h. Deduce what the action does to the grading of a central object when G is abelian.

**Solution.** In the forced output equation set u equal to h and reverse the equality of labels. For an abelian group every element then preserves every homogeneous subspace. The action on that subspace can still be a nontrivial linear representation.
-/

theorem ctrStabilizer {G : Type} (d : CtrGroup G) (g h : G) :
    ctrConj d g h = h ↔ d.op g h = d.op h g := by
  rw [ctrForced d g h h, eq_comm]

/-!
# 55. One fiber per conjugacy class

A G-equivariant family on a finite G-set S assigns a space to each s and an isomorphism from the fiber at s to the fiber at gs for each g. These isomorphisms compose according to multiplication in G. The total direct sum is then a representation with a specified decomposition. For the center under study take S to be G acted on by conjugation.

**Figure 55 · Transport between fibers.** Here gs and hs indicate the action on the base label s. The route through gs acts by g followed by h times the inverse of g.

A union of orbits gives a stable direct summand. To understand simple families it is enough to work on a single orbit. Fix a base point s and let H be its stabilizer. Restriction to the fiber at s gives a representation of H. We now recover every fiber and every transport map from that one representation.

## A choice of representatives

For every x in the orbit choose t(x) with t(x)s = x, taking t(s) = e. Give each x a copy of the space W of an H-representation σ. To carry a vector from x to gx apply σ to

c(g,x) = t(gx)⁻¹ g t(x).

This product fixes s, so the expression makes sense. The transport law follows from c(g,hx)c(h,x) = c(gh,x), by cancellation of t(hx) against its inverse. At s an element of H acts by the original σ. Starting with a family instead, the transports by t(x) from the base fiber identify the rebuilt copies with the original fibers. They commute with every g because g t(x) = t(gx)c(g,x). An intertwiner at s extends to all copies by the same map. Conversely an equivariant map is forced on every fiber by its value at s.

These inverse constructions give an equivalence with representations of H. In particular a simple central object is indexed by a conjugacy class and an irreducible representation of the centralizer of one representative. Its ordinary vector space dimension is the class size times the representation dimension. The representative is a coordinate choice. If the class is changed the support is disjoint, so no isomorphism is possible.

## The cancellation that makes induction work

Encode a transition from one chosen representative a to another b under g by the product b⁻¹ga. First check the equations for arbitrary representatives in a group.
-/

def ctrChange {G : Type} (d : CtrGroup G) (a b g : G) :=
  d.op (d.inv b) (d.op g a)

/-!

**Lemma 55.1 · Putting back the target representative.** The product of b with the transition from a to b under g is ga.

**Proof.** Associate b with its inverse at the start. Their product is the unit. Remove the resulting left unit.
-/

theorem ctrRestore {G : Type} (d : CtrGroup G) (a b g : G) :
    d.op b (ctrChange d a b g) = d.op g a := by
  unfold ctrChange
  rw [← d.assoc, d.ri, d.l]

/-!

**Theorem 55.2 · Composing the transitions.** The transition from b to c under g times the transition from a to b under h is the transition from a to c under gh.

**Proof.** Reassociate until b acts on the second transition. The preceding lemma replaces this pair by ha. Regroup g with h to read off the new transition.
-/

theorem ctrCocycle {G : Type} (d : CtrGroup G) (a b c g h : G) :
    d.op (ctrChange d b c g) (ctrChange d a b h) =
      ctrChange d a c (d.op g h) := by
  change d.op (d.op (d.inv c) (d.op g b)) _ = _
  rw [d.assoc, d.assoc, ctrRestore, ← d.assoc g h]
  rfl

/-!

**Exercise 55.3 · Changing representatives.** Keep the source a fixed and replace the target b by bu. Determine the new transition without using the inverse-of-product formula.

**Solution.** Multiplying the new transition on the left by bu gives ga. The old transition multiplied on the left by b also gives ga. Cancel b and obtain that u times the new transition is the old one. This describes the coordinate change at the target fiber.
-/

theorem ctrNewTarget {G : Type} (d : CtrGroup G) (a b u g : G) :
    d.op u (ctrChange d a (d.op b u) g) = ctrChange d a b g := by
  have k := ctrRestore d a (d.op b u) g
  rw [d.assoc] at k
  have p := congrArg (d.op (d.inv b)) k
  rw [← d.assoc, d.li, d.l] at p
  exact p

/-!
## A dimension checksum

For each class of size m the centralizer has order equal to the group order divided by m. Over the complex numbers the squared dimensions of its irreducibles sum to its order, by decomposing its regular representation. Indeed the multiplicity of a simple V in that representation is the dimension of V, since maps from the regular representation to V are determined freely by the image of the identity basis vector. Thus the contribution of this class to the sum of squared central dimensions is m times the group order. Summing over the classes gives the square of the group order.

**Exercise 55.4 · The contribution of an orbit.** Let m be its size and h its stabilizer order. Assuming the orbit formula mh = n, reduce the contribution m squared times h to m times n.

**Solution.** Associate the two last factors together. The orbit formula replaces their product by n. No division operation is needed, which makes the check valid in natural numbers.
-/

theorem ctrOrbitSize (m h n : Nat) (e : m*h = n) :
    m^2*h = m*n := by
  rw [Nat.pow_two, Nat.mul_assoc, e]

/-!
# 56. Eight simple objects from six elements

Work out the center of vector spaces graded by the symmetric group on three letters. To avoid building an eight by eight table first, classify the simples by support and then compute products whose supports together touch all three conjugacy classes. Work over the complex numbers.

## The inventory

At the identity the centralizer is the whole group. Use A, B and C for the objects corresponding to the trivial, sign and standard plane representations. They have dimensions one, one and two. A transposition has a conjugacy class of size three. A permutation commuting with the transposition must preserve its unique fixed letter. There are two choices, giving the trivial and sign representations of the stabilizer. Call the resulting three-dimensional objects D and E.

A three-cycle r has a class of size two. Its centralizer is the cyclic group generated by r, since a commuting permutation is determined by the image of any one letter on the cycle. Let F, G and H be the induced objects from the characters taking r to 1, ζ and ζ² respectively, where ζ is a primitive cube root of unity. These three objects have dimension two. The list exhausts the simple classes by Chapter 55. In particular the two-dimensional objects cannot be identified by dimension alone.

**Exercise 56.1 · Verify the inventory.** Group the contributions to the squared dimension by support. Check both the number of simple classes and the total squared dimension.

**Solution.** The identity class contributes six. The two transposition objects contribute eighteen, and the three remaining objects contribute twelve. Their sum is thirty-six as predicted, and the class counts sum to eight.
-/

theorem ctrInventory :
    (3+2+3 : Nat) = 8 ∧
    1^2 + 1^2 + 2^2 + 2*3^2 + 3*2^2 = (6:Nat)^2 := by
  decide

/-!
## Squaring the transposition object

Choose the basis of D indexed by transpositions with conjugation permuting the basis. This realizes the trivial stabilizer action. A basis of D ⊗ D is indexed by ordered pairs (s,t) of transpositions, in degree st. Equal pairs give the three copies in degree e. The representation on that fiber permutes the three transpositions. Labeling each by its fixed letter identifies the action with the permutation representation on three letters. The constant line and the sum-zero plane split this as A plus C.

The other six pairs have distinct entries. Their products are evenly divided between r and its inverse, since conjugating by a transposition exchanges the two products. The centralizer of r acts freely on the three pairs with product r. A nonidentity power of r cannot fix either transposition. The action is therefore regular. Its three distinct eigenlines give the three characters used for F, G and H. We obtain

D ⊗ D ≅ A ⊕ C ⊕ F ⊕ G ⊕ H.

The identity and three-cycle classes appear, while the transposition class is absent. This follows already from parity of the product. To see the six pairs concretely label transpositions s(i) = r to the power i times a fixed reflection s. Since srs = r⁻¹, the product s(i)s(j) is r to the power i minus j, with exponents taken modulo three.
-/

def ctrPairDegree (i j : Fin 3) := i - j

/-!

**Proposition 56.2 · All pairs above one degree.** A pair lies above exponent k exactly when its first index is its second index plus k. In particular each choice of second index gives one pair in the fiber.

**Proof.** Add the second index to the difference equation in the cyclic group of order three. Conversely subtract that same index. The code checks the equivalence on all three indices.
-/

theorem ctrPairFiber :
    ∀ i j k : Fin 3, ctrPairDegree i j = k ↔ i = j + k := by
  decide

/-!

**Exercise 56.3 · The centralizer action.** Conjugation by r adds two to each transposition index. Check that this preserves the degree of every pair and fixes none.

**Solution.** In the difference of the two shifted indices the two copies of the shift cancel. The shift is a nonzero element of the cyclic group, so even the first index cannot be fixed. This proves that every orbit of the cyclic action on a fiber has size three.
-/

theorem ctrPairAction :
    ∀ i j : Fin 3, ctrPairDegree (i+2) (j+2) = ctrPairDegree i j ∧
      (i+2,j+2) ≠ (i,j) := by
  decide

/-!
## Reaching the missing support

Tensor D with the pure charge B. The support is unchanged, but on the stabilizer of s the extra factor acts by its nontrivial character. Thus B ⊗ D is E. Likewise B interchanges A and B, fixes C because the standard plane is the sole two-dimensional irreducible of the group, and fixes F, G and H because three-cycles have even sign. Multiplying the square just found by B therefore gives

D ⊗ E ≅ B ⊕ C ⊕ F ⊕ G ⊕ H.

Together with B ⊗ D this accounts for all supports. Notice that the tensor unit occurs in the square but disappears from the mixed product. This is consistent with rigidity, since the permutation basis identifies D with its dual and D and E are inequivalent.

**Exercise 56.4 · A dimension test with a blind spot.** Compare the dimension of the square and the mixed product with the sum of dimensions of their constituents. Can this count distinguish A from B?

**Solution.** Each list contains one line and four objects of dimension two. This gives nine in either case. Replacing A by B does not alter the count. Restricting the stabilizer action in the identity fiber detects the replacement.
-/

theorem ctrBlindSpot (a b : Nat) (ha : a = 1) (hb : b = 1) :
    a+4*2 = 3*3 ∧ b+4*2 = 3*3 := by
  omega

/-!
# 57. Detecting a central object by double crossings

Return to the group with two elements. Its conjugacy classes are singletons and each character takes the odd element to a sign. A simple in the center is now specified by a pair (a,b) of bits. The first is its degree, and the second is the exponent of the sign of its character. The tensor product adds both coordinates modulo two. Every simple has dimension one.

For x = (a,b) and y = (c,d), the braiding uses the half-braiding of y on the degree of x. Its scalar is the sign with exponent ad. Crossing back contributes cb. We have derived the plane of Chapter 41 from the center construction. The double crossing exponent is

B(x,y) = ad + cb modulo two.

A probe at (1,0) reads b. A probe at (0,1) reads a. Their combined answers distinguish all four simples. This calculation is independent of the choice of bases for the four lines, because an automorphism of a line commutes with any basis change. Compare a single crossing between two different lines, whose source and target are written in different orders.
-/

abbrev CtrBit := Bool × Bool

def ctrAnswer (x y : CtrBit) : Bool :=
  xor (x.1 && y.2) (y.1 && x.2)

def ctrReport (x : CtrBit) : CtrBit :=
  (ctrAnswer x (false,true),ctrAnswer x (true,false))

/-!

**Theorem 57.1 · Reading the two probes.** The ordered report with the character probe first and the degree probe second returns the original simple label.

**Proof.** The first probe has degree zero, so its return factor is trivial and its outgoing sign reads the degree of the unknown. The second probe has trivial character and contributes only the return factor. This reads the character of the unknown.
-/

theorem ctrRead (x : CtrBit) : ctrReport x = x := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

/-!

**Exercise 57.2 · Degeneracy of one probe.** Exhibit two distinct labels that the pure degree probe cannot separate. Check that adding the character probe distinguishes them.

**Solution.** Compare the tensor unit with the pure degree line itself. Neither has a nontrivial character, so the degree probe reports the same value. Their degrees differ and the character probe returns different values.
-/

theorem ctrOneProbe :
    let u : CtrBit := (false,false)
    let t : CtrBit := (true,false)
    u ≠ t ∧ ctrAnswer u t = ctrAnswer t t ∧
      ctrAnswer u (false,true) ≠ ctrAnswer t (false,true) := by
  decide

/-!
## From simple labels to multiplicities

For a direct sum of simple lines take the ordinary trace of double crossing with each probe. The result is a signed sum of multiplicities. List the labels in order 00, 10, 01, 11 and let their multiplicities be p, q, r, s. The four readings in the same order are

p + q + r + s,    p + q − r − s,    p − q + r − s,    p − q − r + s.

This is the unnormalized transform of Chapter 43. Adding all four readings extracts four times the vacuum multiplicity. Adding the first two and subtracting the last two extracts four times q, and the other two sign patterns recover r and s. Division by four is harmless over the rationals. Over the integers the divisibilities are tests on a proposed set of readings. Nonnegative multiplicities impose further inequalities.
-/

def ctrScans (p q r s : Int) :=
  (p+q+r+s, p+q-r-s, p-q+r-s, p-q-r+s)

/-!

**Proposition 57.3 · Inverting the readings.** Applying this four-coordinate transform twice multiplies each integer coordinate by four.

**Proof.** Each repeated sign pattern has self-pairing four. Any distinct pair has two agreements and two disagreements, giving zero. Thus in the second transform only the matching coordinate survives. Expansion gives the same four identities directly.
-/

theorem ctrInversion (p q r s : Int) :
    let v := ctrScans p q r s
    ctrScans v.1 v.2.1 v.2.2.1 v.2.2.2 =
      (4*p,4*q,4*r,4*s) := by
  simp only [ctrScans, Prod.mk.injEq]
  omega

/-!

**Exercise 57.4 · A spurious experiment.** A proposed object has readings 2, 2, 2, 0. Show that every reading separately is plausible for a sum of two lines, yet no integer multiplicities realize them together.

**Solution.** The unit probe always sees two. For any nonzero probe a sum of two lines can give two by choosing two trivial responses, or zero by choosing opposite responses. But the four readings sum to six, which would be four times the integer multiplicity of the unit. This is impossible.
-/

theorem ctrImpossible :
    ¬ ∃ p q r s : Int, ctrScans p q r s = (2,2,2,0) := by
  rintro ⟨p,q,r,s,h⟩
  simp only [ctrScans, Prod.mk.injEq] at h
  omega

/-!
## A general transparency test

For any finite group in characteristic zero, test a transparent object of the center first against all objects supported at the identity. Such a test can carry the left regular representation. On a homogeneous piece of degree g the double crossing applies g to that regular representation while leaving the original piece alone. If the piece is nonzero, transparency forces g to be the identity, since the basis vector at the identity would otherwise move.

Our object is now concentrated at the identity, carrying some representation V. Use as the next test the graded space with one basis vector at every group element, with the group acting by conjugation on that basis. It is a valid central object by Chapter 54. On the test vector in degree g the double crossing acts on V by g. Transparency for every test vector makes this representation trivial. Thus every transparent object is a direct sum of copies of the unit. This proves nondegeneracy for these centers directly, without assuming a formula for their modular matrices.
-/

/-!
# 58. How an algebra acts twice

Take an associative unital k-algebra H. In this chapter H can be infinite dimensional, while its representations are finite dimensional left modules. Given modules V and W, how could H act on V ⊗ W? Acting on both entries by the same h works on group elements. On arbitrary algebra elements that recipe is usually quadratic in h. Already replacing the unit by twice the unit would multiply a pure tensor by four instead of two in characteristic zero.

The missing datum is a linear map Δ from H to H ⊗ H. Write Δ(h) as a finite sum of terms h₁ ⊗ h₂, suppressing the summation index. The subscripts denote paired elements in that sum, with no claim of a unique decomposition into pure tensors. Define

h(v ⊗ w) = sum of h₁v ⊗ h₂w.

For the identity and product laws of an action, require Δ to be a unital algebra homomorphism. The algebra H ⊗ H multiplies corresponding entries in order. The two actions of h on three factors come from (Δ ⊗ id)Δ and (id ⊗ Δ)Δ. Require these maps to coincide. This is coassociativity. The action on the unit line should be a unital algebra homomorphism ε from H to k. The two unitors are module maps if applying ε to either factor of Δ recovers the original h under the scalar identification. These are the two counit laws. Together the conditions define a bialgebra.

Conversely, the specified laws make the given tensor into a monoidal product of modules. Intertwiners tensor to intertwiners by applying their equations to each summand. Associators and unitors are the ordinary ones on vector spaces, now equivariant by coassociativity and counitality. Their coherence equations can be checked after forgetting the action because the forgetful functor is faithful.

## The monoid basis

Let M be a monoid and kM the vector space with basis its elements, with multiplication extended linearly in both slots. On each basis element m set Δ(m) = m ⊗ m and ε(m) = 1, then extend linearly. On two basis elements Δ of their product is the tensor of two copies of that product. Thus Δ respects multiplication on the basis and hence everywhere by bilinearity. The same reasoning works for ε. The unit maps to the unit. The two triple maps both send m to three copies of m and removing either copy by ε leaves m. These basis calculations prove the bialgebra laws.

The code tests the operations on labels before extending linearly. The map from labels to Unit records the unique basis label of the counit target. Its coefficient is one.
-/

def linCopy (m : A) := (m,m)

/-!

**Lemma 58.1 · Multiplication on the diagonal.** For any binary operation, copying a product is the same as multiplying the two pairs componentwise after copying.

**Proof.** Both output entries are the product of the original two inputs in their original order. Associativity of the operation is needed to form a monoid algebra but does not enter this particular compatibility.
-/

theorem linCopyLaw (mul : A → A → A) (x y : A) :
    linCopy (mul x y) =
      (mul (linCopy x).1 (linCopy y).1,
       mul (linCopy x).2 (linCopy y).2) := by
  rfl

/-!

**Proposition 58.2 · The two triple maps.** After reassociation, copying the left or right label of a diagonal pair gives the same triple. Both coordinate projections retract copying.

**Proof.** The triple in each case has the input in all three positions. The projections each retain one copy of the input. Compare the role of the associator in Chapter 1.
-/

theorem linCopyTriple (x : A) :
    assoc (pairMap linCopy id (linCopy x)) =
      pairMap id linCopy (linCopy x) ∧
    (linCopy x).1 = x ∧ (linCopy x).2 = x := by
  exact ⟨rfl,rfl,rfl⟩

/-!

**Exercise 58.3 · Copying a sum.** Take two different basis vectors in a plane over the integers. Compare the linear extension of copying on their sum with the outer array of the sum with itself. Exhibit an entry distinguishing them.

**Solution.** The linear extension gives the two diagonal basis tensors only. The outer array contains both mixed terms as well. At the upper right the coefficients are respectively zero and one. Consequently a group algebra acts diagonally by group elements, but a sum of group elements acts by the sum of those diagonal actions.
-/

theorem linCopySum :
    let d := linSum (linOuter linE linE) (linOuter linF linF)
    let v := linPlus linE linF
    d.1.2 = 0 ∧ (linOuter v v).1.2 = 1 := by
  decide

/-!
## Does the category have duals?

Take a monoid with two elements, the identity and an absorbing label z. A module is specified by an idempotent endomorphism representing z. On the unit line z acts as one. On another line L let z act by zero. If D were a left dual of L then the action on L ⊗ D would vanish, so an equivariant cup into that space would kill the unit vector and hence be zero. The first snake on L would be zero, an impossibility.

**Exercise 58.4 · The absorbing action.** For an intertwiner out of a set with identity action into a set where the chosen label acts by a constant c, prove the intertwiner is constant c.

**Solution.** The intertwining equation sends each input back to itself before applying the map and to c after applying the map. In the linear case c is the zero vector, giving the obstruction above.
-/

theorem linAbsorb (f : A → B) (c : B)
    (h : ∀ x, f (id x) = (fun _ : B => c) (f x)) :
    f = fun _ => c := by
  funext x
  exact h x

/-!
Thus Δ and ε explain the tensor product and unit but by themselves cannot explain the existence of caps and cups. In a group algebra we used the inverse to act on a functional. For a general bialgebra the replacement for that inverse is a linear map satisfying two cancellation laws.
-/

/-!
# 59. The antipode as a convolution inverse

The convolution of two linear maps f and g from a coalgebra C to an algebra H is the map f ⋆ g which applies the coproduct of C, applies f and g to the two outputs, and multiplies the results in H. Its value at c is the sum of f(c₁)g(c₂). The unit u sends c to ε(c) times one. Coassociativity and associativity make convolution associative, since both triple products give the sum of f(c₁)g(c₂)h(c₃). The two counit identities give the two unit laws.

Take C = H for a bialgebra H. The identity map of H need not be the unit of convolution. A convolution inverse S for that identity is called an antipode. A bialgebra with an antipode is called a Hopf algebra here. When we need right duals as well as left duals we impose bijectivity of S. The two inverse equations are

sum of S(h₁)h₂ = ε(h)1 = sum of h₁S(h₂).

For a monoid algebra each basis label m has coproduct m ⊗ m. Hence S(m) must be a two-sided inverse to m in the algebra. In a group algebra sending each label to its group inverse and extending linearly works. On the absorbing element of Chapter 58 even the first identity fails, since every product with that element is a scalar multiple of it.

## Uniqueness without coordinates
-/

structure LinConv (U : Type) where
  star : U → U → U
  unit : U
  assoc : ∀ x y z, star (star x y) z = star x (star y z)
  left : ∀ x, star unit x = x
  right : ∀ x, star x unit = x

/-!

**Lemma 59.1 · A one-sided test on each candidate.** If f is a left inverse and g a right inverse of p under an associative unital operation, f equals g.

**Proof.** Insert p ⋆ g for the unit on the right of f. Reassociate and replace f ⋆ p by the unit. Removing the left unit gives g. Applying this to convolution proves uniqueness of the antipode.
-/

theorem linConvUnique (m : LinConv A) (f p g : A)
    (l : m.star f p = m.unit) (r : m.star p g = m.unit) :
    f = g := by
  calc
    f = m.star f m.unit := (m.right f).symm
    _ = m.star f (m.star p g) := by rw [r]
    _ = m.star (m.star f p) g := (m.assoc f p g).symm
    _ = g := by rw [l, m.left]

/-!

**Proposition 59.2 · Reversal of products.** Suppose x and y have two-sided inverses a and b. Then b ⋆ a is a two-sided inverse of x ⋆ y.

**Proof.** On the left associate to expose a ⋆ x, remove it and cancel b ⋆ y. On the right expose y ⋆ b and finish with x ⋆ a. Reversal makes the inner pairs adjacent.
-/

theorem linConvReverse (m : LinConv A) (x y a b : A)
    (ax : m.star a x = m.unit) (xa : m.star x a = m.unit)
    (by' : m.star b y = m.unit) (yb : m.star y b = m.unit) :
    m.star (m.star b a) (m.star x y) = m.unit ∧
    m.star (m.star x y) (m.star b a) = m.unit := by
  constructor
  · rw [m.assoc, ← m.assoc a, ax, m.left, by']
  · rw [m.assoc, ← m.assoc y, yb, m.left, xa]

/-!
## Why an antipode reverses multiplication

Use convolution on maps from H ⊗ H into H. Here the coproduct on an input x ⊗ y has paired outputs x₁ ⊗ y₁ and x₂ ⊗ y₂, summed over both coproducts. The multiplication map μ is the convolution product of the two maps p and q sending x ⊗ y respectively to x ε(y) and ε(x)y. This follows by the two counit identities. Their inverses send that input to S(x) ε(y) and ε(x) S(y), by the antipode identities. Proposition 59.2 shows that the inverse of μ has value S(y)S(x).

On the other hand S after μ is also an inverse to μ. For example its left product with μ takes x ⊗ y to the sum of S(x₁y₁)x₂y₂. The algebra homomorphism law for Δ turns this into the left antipode identity at xy, giving ε(x)ε(y) times one. The right product is identical in form with S on the second term. Uniqueness yields S(xy) = S(y)S(x). Applying an antipode equation to the unit gives S(1) = 1.

**Exercise 59.3 · Comparing the two inverses.** In an abstract convolution monoid suppose t is only known to be a left inverse to the product x ⋆ y. Deduce its value when both factors have specified two-sided inverses.

**Solution.** The preceding product calculation supplies a right inverse, with the factors reversed. Apply the one-sided uniqueness lemma. In particular the argument for antimultiplicativity above did not require separately computing both convolution products with S after μ.
-/

theorem linConvIdentify (m : LinConv A) (x y a b t : A)
    (ax : m.star a x = m.unit) (xa : m.star x a = m.unit)
    (by' : m.star b y = m.unit) (yb : m.star y b = m.unit)
    (ht : m.star t (m.star x y) = m.unit) :
    t = m.star b a := by
  exact linConvUnique m _ _ _ ht
    (linConvReverse m x y a b ax xa by' yb).2

/-!
## Making the cap equivariant

On the linear dual of V define (hφ)(v) = φ(S(h)v). Reversal of multiplication is exactly what makes this a left action.

**Proposition 59.4 · The action on a functional.** If an operator family T reverses products, precomposition by T carries a product gh to the action of g after the action of h.

**Proof.** Evaluating the action of gh at v feeds T(gh)v to the functional. By assumption this is T(h) applied to T(g)v. This is the required iterated precomposition.
-/

theorem linAntiAction (mul : A → A → A) (T : A → B → B)
    (rev : ∀ g h v, T (mul g h) v = T h (T g v))
    (g h : A) (f : B → C) :
    f ∘ T (mul g h) = (f ∘ T h) ∘ T g := by
  funext v
  simp only [Function.comp_apply, rev]

/-!
After acting on φ ⊗ v, evaluation has value the sum of φ(S(h₁)h₂v), equal to ε(h)φ(v). To test coevaluation, identify V ⊗ V∨ with linear endomorphisms as in Chapter 12. A translate of the identity corresponds to the operator sending v to the sum of h₁ S(h₂)v. The other antipode identity gives ε(h) times the identity operator. Thus the cup and cap are module maps and the ordinary snakes prove left duality. If S is bijective, precomposition using its inverse gives the right dual. Applying the inverse antipode to each cancellation equation reverses the factors as required for the other orientation.
-/

/-!
# 60. Primitive elements and the Lie algebra rule

Return to a Lie algebra L over a field of characteristic zero. If x in L acts on V and W, the familiar action on v ⊗ w is

xv ⊗ w + v ⊗ xw.

Why does a sum appear here, while a group element acts on both factors at once? In a first-order calculation with a parameter t satisfying t² = 0, expand (v + t xv) ⊗ (w + t xw). The coefficient of t is exactly the displayed sum. We now derive it algebraically without integrating any Lie algebra to a group.

## Building the universal enveloping algebra

Form the unital tensor algebra T(L), the direct sum of all tensor powers starting at degree zero, with concatenation as product. Take its quotient by the two-sided ideal generated by xy − yx − the bracket of x and y for x,y in L. Denote the quotient by U(L) and use x also for its image. The bracket term lies in degree one before taking the quotient, while the first two terms have degree two.

For an associative algebra R, any linear map from L into R extends to an algebra map from T(L) by multiplication on words and linearity. This map factors through U(L) exactly when the original map intertwines the Lie bracket with the commutator. Apply this to End(V). It identifies representations of L with unital modules over U(L), and a linear map commuting with the generators also commutes with all products and sums, so the morphisms coincide.

Send each x to x ⊗ 1 + 1 ⊗ x. The commutator of the images of x and y has two mixed pairs of terms. Each cancels because x ⊗ 1 commutes with 1 ⊗ y and similarly with x and y exchanged. The surviving commutators are the original bracket in each slot. The universal property thus defines the coproduct on U(L). On a generator either triple coproduct places x in each of the three positions once, with units elsewhere. The two maps are algebra homomorphisms agreeing on generators, so they coincide. Sending generators to zero gives the counit with the required laws.

Define S by reversing words and replacing each letter x by −x. On a defining relation this acts by negation of the relation, so it descends. Each antipode identity holds on x by cancellation, and on the unit. If the left identity holds at a and b, then on ab its left side is the sum of S(b₁) S(a₁) a₂ b₂. Contract first the middle pair using the identity for a and then the outer pair using the identity for b. This yields ε(a)ε(b) times one. The right identity follows by contracting the middle b pair in the opposite product. Induction and linearity prove the laws everywhere. In particular the dual action on a functional is the negative transpose of the original Lie action.

## A calculation in the standard representation

Let E and F be upper and lower off-diagonal matrix units. Their commutator is the diagonal H with entries one and minus one. To avoid confusing this matrix with a Hopf algebra we call it the weight matrix. Use integer matrices for exact arithmetic and extend the identities to the characteristic zero field.
-/

def linRaising := linAt ((0,1),(0,0))
def linLowering := linAt ((0,0),(1,0))
def linWeightMat := linAt ((1,0),(0,-1))

def linBracket (m n : LinMat) : LinMat :=
  fun i j => linMul m n i j - linMul n m i j

/-!

**Lemma 60.1 · The weight matrix.** The commutator of E with F is the weight matrix. The commutators of that matrix with E and F are respectively twice E and minus twice F.

**Proof.** The two products EF and FE are the first and second diagonal projections. Their difference gives the weight matrix. Left multiplication by this matrix changes the sign of the second row, and right multiplication changes the sign of the second column. Subtracting gives the other two formulas.
-/

theorem linSlTwo :
    linBracket linRaising linLowering = linWeightMat ∧
    linBracket linWeightMat linRaising =
      (fun i j => 2 * linRaising i j) ∧
    linBracket linWeightMat linLowering =
      (fun i j => -2 * linLowering i j) := by
  refine ⟨?_,?_,?_⟩ <;> funext i j <;>
    cases i <;> cases j <;> decide

/-!

**Exercise 60.2 · What survives the trace?** Show that every commutator of two plane matrices has trace zero.

**Solution.** Addition of the diagonal differences yields the difference of the two traces. They agree by cyclicity. In characteristic zero the identity of the plane therefore cannot be one of these commutators.
-/

theorem linCommutatorTrace (m n : LinMat) :
    linTrace (linBracket m n) = 0 := by
  have h := linCyclic m n
  unfold linTrace at h
  simp only [linTrace, linBracket]
  omega

/-!
For a tensor written as a two by two array T, Chapter 11 gives the primitive action as mT + T m transposed on the last factor. The antisymmetric tensor has upper right coefficient one, lower left coefficient minus one and zero diagonal.
-/

def linLieAct (m t : LinMat) : LinMat :=
  fun i j => linMul m t i j + linMul t (linTrn m) i j

def linWedge := linAt ((0,1),(-1,0))

/-!

**Proposition 60.3 · The determinant line.** Acting on the antisymmetric tensor by any plane matrix m under the primitive rule multiplies it by the trace of m.

**Proof.** The diagonal coefficients each contain an entry and its negative. The upper right coefficient is the sum of the diagonal entries of m and the lower left coefficient its negative. Thus the result has the same alternating shape scaled by the trace.
-/

theorem linWedgeTrace (m : LinMat) :
    linLieAct m linWedge =
      (fun i j => linTrace m * linWedge i j) := by
  funext i j
  cases i <;> cases j <;>
    simp [linLieAct, linWedge, linTrn, linMul, linTrace, linAt] <;>
    omega

/-!

**Exercise 60.4 · A trivial subrepresentation.** Deduce that every commutator acts by zero on the antisymmetric tensor. Why does this give a nonzero invariant for the Lie algebra of trace-zero plane matrices?

**Solution.** Insert the zero trace into the preceding identity. The same computation applies directly to every trace-zero matrix. The upper right coefficient of the tensor is one, so it spans a line on which each Lie element acts by zero, as required for a trivial Lie module.
-/

theorem linWedgeKilled (m n : LinMat) :
    linLieAct (linBracket m n) linWedge = (fun _ _ => 0) ∧
      linWedge false true = 1 := by
  rw [linWedgeTrace, linCommutatorTrace]
  exact ⟨by simp, rfl⟩

/-!
Elements x with Δ(x) = x ⊗ 1 + 1 ⊗ x are called primitive. The mixed-term cancellation above proves that primitive elements in any bialgebra are closed under commutator. For a group-like element g with Δ(g) = g ⊗ g and ε(g) = 1, one obtains simultaneous action instead. These two coproducts organize two different representation-theoretic rules in the same language.
-/

/-!
# 61. Recovering an algebra from what was forgotten

Suppose we are handed the finite dimensional modules of a finite dimensional algebra H and the functor F sending each module to its underlying vector space. We can observe all linear maps F(f) coming from intertwiners f. Can we recover H from these observations? The point is to ask for operations on the underlying spaces compatible with all observed maps.

Let End(F) denote the algebra of natural endomorphisms of F. For every module V choose a linear operator t(V) such that f t(V) = t(W) f for every module map f from V to W. Composition and addition are pointwise. The components t(V) themselves do not have to commute with the H-action. Imposing that stronger condition would lose elements of H.

Each a in H defines such a family by t(V)(v) = av. For the converse use the regular left module H, which is present because of finite dimensionality. Given v in V, the map fᵥ from H to V sending h to hv intertwines left actions. Put a = t(H)(1). Then

t(V)(v) = t(V)(fᵥ(1)) = fᵥ(t(H)(1)) = av.

Thus the algebra map from H into End(F) is surjective. It is injective by the same evaluation at one. It preserves products in their given order, since applying b first and a second acts by ab. For comparison, module endomorphisms of the regular left module alone act by right multiplication and give the opposite multiplication order.

## The regular test without linearity

Strip away addition. Let the monoid of Chapter 59 act on types, and use all maps preserving its action. The next declarations formalize the entire recovery of a natural family in this setting. The tests can involve arbitrary types in the same universe as the monoid.
-/

structure LinAction {M : Type} (m : LinConv M) (U : Type) where
  act : M → U → U
  one : ∀ u, act m.unit u = u
  mul : ∀ a b u, act (m.star a b) u = act a (act b u)

def linRegular {M : Type} (m : LinConv M) : LinAction m M :=
  ⟨m.star,m.left,m.assoc⟩

structure LinFamily {M : Type} (m : LinConv M) where
  op : (U : Type) → LinAction m U → U → U
  natural : ∀ {U V : Type} (p : LinAction m U)
    (q : LinAction m V) (f : U → V),
    (∀ a u, f (p.act a u) = q.act a (f u)) →
      ∀ u, f (op U p u) = op V q (f u)

/-!

**Lemma 61.1 · The arrow through a point.** For any action p and point x, the map from the regular action sending a to a acting on x is equivariant and sends the unit to x.

**Proof.** Translating a by b on the regular side gives ba. Acting by that product is acting first by a and then by b. This is precisely equivariance. The last assertion is the unit law.
-/

theorem linOrbitArrow {M : Type} (m : LinConv M)
    (p : LinAction m A) (x : A) :
    let f := fun a => p.act a x
    (∀ b a, f (m.star b a) = p.act b (f a)) ∧ f m.unit = x := by
  exact ⟨fun b a => p.mul b a x, p.one x⟩

/-!

**Theorem 61.2 · Recovering all values.** For a natural family t, its operator at every action is the action of its regular value at the unit.

**Proof.** Apply naturality to the orbit arrow of the desired point and evaluate at the unit. The regular component followed by the orbit arrow applies the recovered element to the point. In the opposite order the orbit arrow reaches that point first, yielding exactly the desired component.
-/

theorem linRecover {M : Type} (m : LinConv M) (t : LinFamily m)
    (p : LinAction m A) (x : A) :
    t.op A p x = p.act (t.op M (linRegular m) m.unit) x := by
  have h := t.natural (linRegular m) p (fun a => p.act a x)
    (linOrbitArrow m p x).1 m.unit
  rw [p.one] at h
  exact h.symm

/-!

**Exercise 61.3 · Which element?** Suppose two elements act alike on every point of every action. Prove that they are equal.

**Solution.** Choose the regular action and evaluate at the unit. Both results reduce by the right unit law, leaving equality of the elements themselves.
-/

theorem linDistinguish {M : Type} (m : LinConv M) (a b : M)
    (h : ∀ U (p : LinAction m U) x, p.act a x = p.act b x) :
    a = b := by
  have eq := h M (linRegular m) m.unit
  change m.star a m.unit = m.star b m.unit at eq
  rw [m.right, m.right] at eq
  exact eq

/-!
Every element indeed supplies a family. Naturality here is just the defining law of an equivariant map.
-/

def linOperation {M : Type} (m : LinConv M) (a : M) :
    LinFamily m where
  op _ p x := p.act a x
  natural _ _ _ h x := h a x

/-!

**Exercise 61.4 · The product test.** Evaluate the composite of the operations of a and b, with b acting first, on the unit of the regular action. Which order of multiplication do you recover?

**Solution.** The action of b at the unit returns b. The outer action multiplies by a on the left, giving ab. Knowing a family only up to how it behaves under addition would not have identified this order.
-/

theorem linRegularProduct {M : Type} (m : LinConv M) (a b : M) :
    let r := linRegular m
    (linOperation m a).op M r
      ((linOperation m b).op M r m.unit) = m.star a b := by
  change m.star a (m.star b m.unit) = m.star a b
  rw [m.right]

/-!
## Recovering the coproduct

Return to finite dimensional H and now suppose that it is a bialgebra. Remember also the tensor comparisons of F. For t in End(F), transfer t(V ⊗ W) across the comparison to get an operator on F(V) ⊗ F(W), natural in the two modules separately. Evaluate this operator at the pair of regular modules on 1 ⊗ 1. The result is an element d of H ⊗ H. Naturality under the two orbit maps at v and w shows that the operator on v ⊗ w is the image of d under their tensor product. Pure tensors span, so this determines the entire family. For t given by a the recovered element is exactly Δ(a). Its action on the unit line recovers ε(a).

This proves recovery starting with the module category and its actual forgetful functor. The general finite reconstruction theorem starts instead with a finite tensor category and a faithful exact k-linear strong monoidal functor to vector spaces, called a fiber functor. In that theorem one must also prove that the recovered action gives an equivalence to modules and recover the antipode from duality. See the reading guide for that direction. The regular-module argument above would have been circular had we assumed such a module at the outset of the general theorem.
-/

/-!
# 62. Four dimensions and a nonsplit extension

There is no need to leave characteristic zero to encounter a finite dimensional Hopf algebra whose representation category fails to be semisimple. Work over the complex numbers. Consider Sweedler's algebra generated by g and x with

g² = 1,  x² = 0,  gx = −xg.

Any word reduces to a combination of 1, g, x and gx by moving every g to the left. To see that the four words are independent, take a vector space on basis e(i,j) with i and j zero or one. Let g interchange i with its opposite. Let x kill the j = 1 entries and take e(i,0) to e(i,1) with sign plus for i zero, minus for i one. These operators satisfy the three relations, since moving g past x reverses that sign. Acting on e(0,0) by the four words produces four distinct basis vectors. A linear dependence in the algebra would give one between them.

## A skew primitive coproduct

Use Δ(g) = g ⊗ g and Δ(x) = x ⊗ 1 + g ⊗ x. Give g counit one and x counit zero. A convention with the two factors of each coproduct exchanged is also common. For the formulas here keep the g in the first factor of the second term.

Check the relations in the tensor product algebra. The square of Δ(g) is the unit. In the square of Δ(x) both pure squares vanish and the mixed terms are (xg + gx) ⊗ x, hence zero. Multiplying Δ(g) into either term of Δ(x) in opposite orders changes the sign because exactly one position contributes a factor x. Thus Δ extends as an algebra map. The two triple coproducts on x both give the sum of x ⊗ 1 ⊗ 1, g ⊗ x ⊗ 1 and g ⊗ g ⊗ x. On g both give three copies of g. The counit equations follow directly on the same generators.

Define S by reversing products, sending g to g and x to −gx. The new images again have the required squares and anticommute, so reversing products respects the relations. On g the antipode equations reduce to g² = 1. On x the left sum is −gx + gx and the right sum is x − g²x. Both vanish. The argument on products from Chapter 60 finishes the verification. Applying S twice gives S²(g) = g and S²(x) = gxg = −x. Thus S has order four. Its square is conjugation by g, giving a concrete instance in which double duality changes the action before a comparison is chosen.

## A two-dimensional witness

Let g act on u,v with eigenvalues one and minus one respectively. Send u to v under x and send v to zero. In the matrix notation of Chapter 60 these actions are the weight matrix and the lowering matrix.
-/

def linHZero : LinMat := fun _ _ => 0

/-!

**Proposition 62.1 · The defining relations.** The weight and lowering matrices satisfy all three relations of the algebra.

**Proof.** Squaring the diagonal signs gives the identity. Applying the lowering matrix twice kills both basis vectors. Left multiplication changes the sign of its sole nonzero row while right multiplication leaves its sole nonzero column unchanged, so the two products are negatives.
-/

theorem linSweedlerRep :
    linMul linWeightMat linWeightMat = linDelta ∧
    linMul linLowering linLowering = linHZero ∧
    linMul linWeightMat linLowering =
      (fun i j => -linMul linLowering linWeightMat i j) := by
  refine ⟨?_,?_,?_⟩ <;> funext i j <;>
    cases i <;> cases j <;> decide

/-!

**Exercise 62.2 · Detecting the square of the antipode.** Compute the action of gxg and distinguish it from the original action of x by a single entry.

**Solution.** The first g fixes u, x sends u to v and the last g changes its sign. Starting at v the result is zero. Thus gxg acts as minus the lowering matrix. Its lower left entry is minus one instead of one.
-/

theorem linTwistedAction :
    let t := linMul (linMul linWeightMat linLowering) linWeightMat
    t = (fun i j => -linLowering i j) ∧
    t true false ≠ linLowering true false := by
  constructor
  · funext i j
    cases i <;> cases j <;> decide
  · decide

/-!
The line spanned by v is a submodule, with g acting by minus one and x by zero. The quotient is the trivial line. Every lift of the unit vector of the quotient is u + av, which x sends to v independently of a. It cannot be the image of a module section because x kills that quotient vector. Thus this gives a nonsplit short exact sequence, over a field where ordinary finite group representations are semisimple.

**Lemma 62.3 · The obstruction in coordinates.** With lower-left matrix unit acting on integer columns, no column of first coordinate one is killed by the action.

**Proof.** The lower output coefficient equals the upper input coefficient, regardless of the second coordinate. Hence the lower output is one, contradicting vanishing. The same formula works over the complex numbers.
-/

theorem linNoLiftSweedler (a : Int) :
    linLowering true false * 1 + linLowering true true * a ≠ 0 := by
  simp [linLowering, linAt]

/-!
## Testing an ordinary crossing

Let V denote this plane. The formula for x on V ⊗ V is the sum of the two Kronecker products x ⊗ id and g ⊗ x. The action on v ⊗ u is −v ⊗ v, while the action on u ⊗ v is v ⊗ v. The ordinary flip fixes v ⊗ v, so it cannot intertwine these actions. This calculation excludes the ordinary flip only. Deciding whether some other natural crossing works requires its own hexagon test.
-/

def linSkewTensor (i j a b : Bool) :=
  linKron linLowering linDelta i j a b +
    linKron linWeightMat linLowering i j a b

/-!

**Exercise 62.4 · A coefficient of the failed square.** Use false for u and true for v. Compute the coefficient of v ⊗ v after the skew action on the two mixed basis inputs.

**Solution.** For v ⊗ u only the second term acts, contributing minus one. For u ⊗ v only the first term acts, contributing one. Equivariance of the flip would identify these distinct coefficients.
-/

theorem linFlipFails :
    linSkewTensor true true true false = -1 ∧
    linSkewTensor true true false true = 1 := by
  decide

/-!

**Proposition 62.5 · A square-zero tensor operator.** The four by four matrix of the skew action has square zero.

**Proof.** The first and second Kronecker summands square to zero by the defining relation for x. Their cross terms have first factors xg and gx and common second factor x. They cancel by anticommutation. The code sums the four possible intermediate labels for each pair of input and output labels.
-/

theorem linSkewNil (i j a b : Bool) :
    let t := fun r s =>
      linSkewTensor i j r s * linSkewTensor r s a b
    t false false + t false true + t true false + t true true =
      0 := by
  cases i <;> cases j <;> cases a <;> cases b <;> decide

/-!
The same minus sign that blocks the flip makes the square-zero relation survive tensoring. If we used the primitive rule of Chapter 60 here, the square on u ⊗ u would instead be twice v ⊗ v. The difference between these rules is forced by the algebra relation. Knowing the action on individual objects without the comparison on pairs would have concealed it.
-/

/-!
# 63. A seminar on adjacent projections

How much of the endomorphism algebra of a tensor power can we generate with just one local operation? In the Fibonacci category take the projection onto the unit summand of X tensor X and follow it by the inclusion of that summand. On four factors apply this endomorphism at adjacent positions i and i plus one, using associators to expose that pair. Call the result P i. We will compute the algebra generated by P1, P2 and P3, and find the relation that makes a plausible dimension count fail.

Revisit Chapters 28–31 before starting the calculation. Write a for either root of a squared plus a equals one. Put d equal to one plus a, so ad = 1. This d is the value of a loop using the chosen cup and cap. If a is negative, d is negative as well. In that case d differs from the positive Frobenius–Perron dimension.

## Three factors and a change of basis

First restrict to the two paths from three X inputs to X. The left pair projection E in left coordinates keeps the first entry and kills the second. To project the last pair, move to right coordinates, apply the same coordinate projection and return. The result F is M E M since M is its own inverse. The following formulas operate on coefficients in the quadratic ring of Chapter 29. As before, identities on these columns imply identities of complex matrices after choosing either root.
-/

abbrev FusTwo := FusCoeff × FusCoeff

def fusE (v : FusTwo) : FusTwo := (v.1, (0,0))

def fusSwitch (v : FusTwo) := fusM v.1 v.2

def fusF (v : FusTwo) := fusSwitch (fusE (fusSwitch v))

def fusScaleTwo (v : FusTwo) : FusTwo := (fusA v.1, fusA v.2)

/-!

**Exercise 63.1 · The second projection.** Compute F on (x,y). Locate its image line, and compare the kernel with that of E.

**Solution.** Moving to right coordinates gives first entry ax plus y. Keeping only this entry and moving back gives two equal entries, each a times that quantity. The image is the diagonal line since a is nonzero. Its kernel is the line y equals negative ax, whereas E has kernel x equal to zero.
-/

theorem fusRightProjector (x y : FusCoeff) :
    fusF (x,y) =
      let t := fusA (fusPlus (fusA x) y)
      (t,t) := by
  rcases x with ⟨p,q⟩
  rcases y with ⟨r,s⟩
  simp only [fusF, fusSwitch, fusM, fusE, fusPlus, fusMinus,
    fusA, Prod.mk.injEq]
  omega

/-!

**Lemma 63.2 · Idempotence.** Applying either projection twice gives its original action.

**Proof.** For E, discarding a zero entry has no effect. In the composite F F, the central two changes of coordinates cancel by involutivity. This leaves E E between M on either side. Simplifying E E gives F.
-/

theorem fusTwoIdempotents (v : FusTwo) :
    fusE (fusE v) = fusE v ∧ fusF (fusF v) = fusF v := by
  have twice (w : FusTwo) : fusSwitch (fusSwitch w) = w :=
    fusInvolution w.1 w.2
  constructor
  · rfl
  · unfold fusF
    rw [twice]
    rfl

/-!

**Proposition 63.3 · Compression to the image.** E F E equals a squared times E, and F E F equals a squared times F.

**Proof.** On the line kept by E, moving through F changes (x,0) into the diagonal pair with entries a squared times x. Applying E again proves the first formula. Conjugate by M to exchange E and F and obtain the second. The coefficient calculation below checks both orders.
-/

theorem fusAdjacentTwo (v : FusTwo) :
    fusE (fusF (fusE v)) = fusScaleTwo (fusScaleTwo (fusE v)) ∧
    fusF (fusE (fusF v)) = fusScaleTwo (fusScaleTwo (fusF v)) := by
  rcases v with ⟨⟨p,q⟩,⟨r,s⟩⟩
  simp only [fusF, fusSwitch, fusM, fusE, fusPlus, fusMinus,
    fusA, fusScaleTwo, Prod.mk.injEq]
  omega

/-!

**Exercise 63.4 · Order matters.** Find an input that distinguishes E F from F E. Explain the choice using the two kernels.

**Solution.** Choose a vector killed by E but kept nonzero by F. The second standard basis vector works. Applying F then E retains a as its first entry. Applying E first yields zero.
-/

theorem fusOrderWitness :
    ∃ v : FusTwo, fusE (fusF v) ≠ fusF (fusE v) := by
  exact ⟨((0,0),(1,0)), by decide⟩

/-!
## When can both projections be orthogonal?

On the three-input space with output I each adjacent pair is forced to have label X, so both projections vanish. On the two-dimensional space just studied they are nonzero. Suppose there is a positive definite Hermitian inner product on that space for which both projections are self-adjoint. On a unit vector in the image of E the inner product with E F E applied to that vector equals the squared norm of its F projection. It must lie between zero and one. Thus a squared is at most one. The negative root is less than negative one, so it fails this test.

For the positive root the coordinate basis with squared lengths a and one gives a positive definite form making E orthogonal. The two columns of M are orthogonal for this form because the mixed product is a squared minus a squared. Their squared lengths are a cubed plus a squared and a plus a squared, which equal a and one. Therefore M preserves the form and F is orthogonal too. This answers the local question. A compatible family of inner products on every morphism space would require a separate construction.

# 64. Four strands and two matrix blocks

The fourth power of X has multiplicities two and three. Its endomorphism algebra is the direct sum of two full matrix algebras, one of size two and one of size three, by Chapter 19. The total dimension is thirteen. We shall prove that the three adjacent projections generate every one of these endomorphisms.

## Positions in the three-dimensional block

Use the fully left path order of Chapter 30 with output X. Write the coordinates as (x,y,z). The projection P1 selects just x because only the first path has initial pair I. For P2 the move B of that chapter mixes the first and third positions. The middle position has first triple output I and is killed by projection of its inner pair to the unit. Conjugating P1 by B therefore gives P2.

For P3 use the short route D P D to the fully right basis. The order of the last pair on the right puts the unit channel first. The route matrix is its own inverse since D and P are involutions. Its first row is (0,a,1) and its first column is (0,a,a). The product of this column with the row gives P3. On the two-dimensional block of total output I the corresponding short route was the identity. There P1 and P3 both act by E, while P2 acts by F.
-/

def fusPone (v : FusState) : FusState := (v.1,(0,0),(0,0))

def fusPtwo (v : FusState) : FusState :=
  let t := fusA (fusPlus (fusA v.1) v.2.2)
  (t,(0,0),t)

def fusPthree (v : FusState) : FusState :=
  let t := fusA (fusPlus (fusA v.2.1) v.2.2)
  ((0,0),t,t)

def fusRoute (v : FusState) := fusD (fusP (fusD v))

def fusScaleThree (v : FusState) : FusState :=
  (fusA v.1,fusA v.2.1,fusA v.2.2)

/-!

**Proposition 64.1 · Recovering the formulas.** Conjugating the first coordinate projection by B and by the short route gives the displayed second and third projections respectively.

**Proof.** For B the selected coordinate after the first move is ax plus z. Returning with only that coordinate gives equal contributions to positions one and three. For the short route the selected coordinate is ay plus z. Its return contributions occupy positions two and three. Each return contributes the factor a.
-/

theorem fusRotateProjectors (v : FusState) :
    fusBlockB (fusPone (fusBlockB v)) = fusPtwo v ∧
    fusRoute (fusPone (fusRoute v)) = fusPthree v := by
  rcases v with ⟨⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩
  simp only [fusRoute, fusD, fusP, fusBlockB, fusPone, fusPtwo,
    fusPthree, fusM, fusA, fusPlus, fusMinus, Prod.mk.injEq,
    true_and]
  omega

/-!

**Exercise 64.2 · Disjoint pairs.** Show that the first and third projections annihilate one another in the three-dimensional block. Why does the same assertion fail on the whole object?

**Solution.** Each projection reads only coordinates set to zero by the other. Equivalently, both pairs having label I would force total output I. In the block of total output I they coincide with the nonzero idempotent E. On the whole object they commute and their product is supported precisely in the smaller block.
-/

theorem fusDisjoint (v : FusState) :
    fusPone (fusPthree v) = ((0,0),(0,0),(0,0)) ∧
    fusPthree (fusPone v) = ((0,0),(0,0),(0,0)) := by
  exact ⟨rfl,rfl⟩

/-!

**Lemma 64.3 · The two new idempotents.** The second and third projections square to themselves on the three-dimensional block.

**Proof.** Each is conjugate to the first projection by an involution. In coordinates an input with equal entries t in the two active positions is sent to equal entries a times the sum at plus t. The quadratic equation returns t.
-/

theorem fusSquareLocal (v : FusState) :
    fusPtwo (fusPtwo v) = fusPtwo v ∧
    fusPthree (fusPthree v) = fusPthree v := by
  rcases v with ⟨⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩
  simp only [fusPtwo, fusPthree, fusA, fusPlus, Prod.mk.injEq,
    true_and]
  omega

/-!

**Exercise 64.4 · Overlapping pairs.** Verify the two compression identities for positions two and three. Describe the significance of the common third coordinate.

**Solution.** The image of P2 has the form (t,0,t). Applying P3 gives (0,at,at) and applying P2 again gives (a squared times t,0,a squared times t). In the opposite order exchange the first two coordinates. Only the third coordinate passes directly between the two projections. The identities for positions one and two follow from Chapter 63 on the first and third coordinates with zero on the middle coordinate.
-/

theorem fusAdjacentThree (v : FusState) :
    fusPtwo (fusPthree (fusPtwo v)) =
      fusScaleThree (fusScaleThree (fusPtwo v)) ∧
    fusPthree (fusPtwo (fusPthree v)) =
      fusScaleThree (fusScaleThree (fusPthree v)) := by
  rcases v with ⟨⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩
  simp only [fusPtwo, fusPthree, fusA, fusPlus, fusScaleThree,
    Prod.mk.injEq]
  omega

/-!
## Generating all thirteen dimensions

A rank one operator has the form column times row. The product of two such operators is the first column times the last row, scaled by the value of the first row on the second column. A product along a chain gives the same formula with a scalar for every consecutive pair. This lets us build an entire matrix algebra without computing any large determinant.

In the three-dimensional block take columns (1,0,0), (1,0,1), (0,1,1) and corresponding rows (1,0,0), (a squared,0,a), (0,a squared,a). Their outer products give P1, P2, P3. The columns are independent by reading the second, third and first coordinates in that order. The rows are independent by the same test. For each neighboring pair of indices the two possible evaluations are nonzero, as is also implied by the compression relations. A path of neighboring indices joins any starting index to any ending index. Its product therefore gives a nonzero multiple of the desired column times row. All nine such products span the full matrix block, since we used bases of the space and its dual.

We must still separate the blocks. The product P1 P3 gives E in the small block and zero in the large block. Multiply this product by P2 on the left, on the right, or on both sides. Together the four resulting small matrices are E, F E, E F and F E F. Their columns range over the two independent lines spanned by (1,0) and (1,1), and their rows over the independent rows (1,0) and (a squared,a). All four outer products occur up to nonzero factors. This gives every matrix supported on the small block. Subtract the small component from each of the nine previously obtained products. Their remaining parts span the entire large block independently. The three projections generate the full endomorphism algebra as claimed.
-/

/-!
# 65. The missing four-strand projector

To separate local relations from the effects of a particular category, introduce a universal unital complex algebra with generators p1, p2, p3. Each generator squares to itself, p1 and p3 commute, and pi pj pi equals a squared times pi whenever i and j are adjacent. This is the Temperley–Lieb algebra on four strands at loop parameter d in projection normalization. In the convention with generators ei equal to d times pi, the square of ei is d times ei and the adjacent triple product ei ej ei equals ei. The two presentations agree because ad = 1.

Chapters 63 and 64 give a surjective algebra map to the endomorphisms of the fourth tensor power by sending pi to Pi. The question is whether injectivity follows. We will bound the dimension from above by reducing words, then exhibit a nonzero element that the map kills.

## Fourteen possible words

Write a string of digits for a product of generators and the empty string for the identity. The following list spans the algebra. It has the empty word, then 1, 2, 3, then 12, 13, 21, 23, 32, then 123, 132, 213, 321, and finally 2132.

Here is a way to verify completeness. Commute 31 into 13, remove doubled letters and shorten each adjacent triple of the form iji to i, keeping its scalar factor. Every intermediate word of length two is now on the list. Appending one digit at a time, the only length three possibilities after these reductions are 123, 132, 213 and 321. For example 231 becomes 213, and 313 commutes to 133 and shortens. In extending these four words the only irreversible increase is 213 followed by 2. Indeed 1231 becomes 1213, 1321 becomes 3121 and 1323 contains 323. The extension 3213 becomes 3231. All other extensions except 2132 shorten immediately or commute a repeated digit together. Finally 21321 becomes 23121, 21322 ends with a double, and 21323 contains 323. Induction on word length proves the bound fourteen.

## A candidate for the kernel

In the universal algebra form q2 equal to the identity minus p1. Next take q3 equal to q2 minus d times q2 p2 q2. Finally take q4 equal to q3 minus d squared times q3 p3 q3. These are the first steps of the Jones–Wenzl recursion at our parameter. We will compute their images before proving that q4 is an idempotent.

For the two-dimensional block q2 keeps only the second coordinate. For the three-dimensional block it keeps the last two. The code applies the scalar d by the function fusCap of Chapter 31.
-/

def fusQsmall (v : FusTwo) : FusTwo := ((0,0),v.2)

def fusQlarge (v : FusState) : FusState := ((0,0),v.2)

def fusThirdSmall (v : FusTwo) : FusTwo :=
  let w := fusF (fusQsmall v)
  ((0,0), fusMinus v.2 (fusCap w.2))

def fusThirdLarge (v : FusState) : FusState :=
  let w := fusPtwo (fusQlarge v)
  ((0,0), fusMinus v.2.1 (fusCap w.2.1),
    fusMinus v.2.2 (fusCap w.2.2))

/-!

**Exercise 65.1 · The smaller block disappears.** Compute the image of q3 on the block of output I.

**Solution.** On input (x,y) the first q2 returns (0,y). Applying F gives (ay,ay). Applying q2 again and multiplying by d gives (0,y) since da equals one. Subtracting this from the first result gives zero.
-/

theorem fusThirdVanishes (v : FusTwo) :
    fusThirdSmall v = ((0,0),(0,0)) := by
  rcases v with ⟨⟨p,q⟩,⟨r,s⟩⟩
  simp only [fusThirdSmall, fusQsmall, fusF, fusE, fusSwitch,
    fusM, fusA, fusCap, fusMinus, fusPlus, Prod.mk.injEq,
    true_and]
  omega

/-!

**Proposition 65.2 · The last surviving line.** On the block of output X the image of q3 keeps the second coordinate alone.

**Proof.** After q2 the input is (0,y,z). The projection P2 gives (az,0,az). Reapplying q2 leaves the last entry and multiplying by d restores z there. Subtraction from (0,y,z) leaves (0,y,0).
-/

theorem fusThirdLine (v : FusState) :
    fusThirdLarge v = ((0,0),v.2.1,(0,0)) := by
  rcases v with ⟨⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩
  simp only [fusThirdLarge, fusQlarge, fusPtwo, fusCap, fusA,
    fusMinus, fusPlus, Prod.mk.injEq, true_and]
  omega

/-!

**Exercise 65.3 · The last compression.** Compute q3 P3 q3 on the large block, using q3 here for its image.

**Solution.** Only (0,y,0) survives the first q3. Then P3 gives two equal active entries, each a squared times y. The second q3 keeps just the middle one. Thus this compression is a squared times the image of q3.
-/

theorem fusLastCompression (v : FusState) :
    fusThirdLarge (fusPthree (fusThirdLarge v)) =
      fusScaleThree (fusScaleThree (fusThirdLarge v)) := by
  rw [fusThirdLine, fusThirdLine]
  rcases v with ⟨⟨p,q⟩,⟨r,s⟩,⟨t,u⟩⟩
  simp only [fusPthree, fusScaleThree, fusA, fusPlus,
    Prod.mk.injEq]
  omega

/-!

**Lemma 65.4 · Cancellation at the fourth step.** Multiplying the compressed coefficient a squared times y twice by d restores y. Consequently the two terms of q4 agree on the remaining line.

**Proof.** Apply the identity da = 1 twice, first to ay and then to y. The second identity in the code writes out the resulting subtraction.
-/

theorem fusFourthZero (y : FusCoeff) :
    fusCap (fusCap (fusA (fusA y))) = y ∧
    fusMinus y (fusCap (fusCap (fusA (fusA y)))) = (0,0) := by
  rcases y with ⟨p,q⟩
  simp only [fusA, fusCap, fusMinus, fusPlus, Prod.mk.injEq]
  omega

/-!
## Identifying the quotient

The image of q4 now vanishes on both blocks. Yet the universal algebra has a character sending every generator to zero and the identity to one. All defining relations hold under this assignment. The recursion sends q2, q3 and q4 to one under that character, so q4 is nonzero in the universal algebra.

The image dimension is thirteen by Chapter 64 and the kernel has dimension at least one. Since fourteen words span, the dimension must be exactly fourteen and the kernel is the line generated by q4. In particular the fourteen words are independent. The kernel is an ideal, so the square of q4 belongs to this same line. Applying the character determines the scalar to be one. The same argument applied to products with each generator, on either side, gives zero. This proves the projector property and the turnback relations without assuming a diagram basis theorem.

The local relations alone permit one extra line. Passing to Fibonacci tensor powers kills exactly that line. The calculation also gives an independent way to test a proposed realization. Its endomorphism representation must account for both output blocks before a count of paths can identify its kernel.
-/

/-!
# 66. Which charges can become invisible?

Take the four-line theory from Chapter 41. Suppose we wish to identify the electric charge e with the unit. We shall need to identify every charge x with x + e as well, since identifications should survive tensoring. What should happen to m? Its double crossing with e is negative, while a double crossing with the unit is positive. If both m and the identification survived, the same process would have two different values. Thus some charges must be discarded before taking the quotient.

In the next three chapters we solve a problem about pointed nondegenerate theories in two ways. First use character sums to work directly with their labels. Then calculate the corresponding local modules for an explicit algebra. The question is one of condensation, the passage to a new theory in which a chosen collection of charges is absorbed into the unit.

## A subgroup and its orthogonal complement

Let (A,q) be a finite metric group as in Chapter 42. Write b for the polarization, so q(x+y) = q(x) q(y) b(x,y). We wish to retain the twists of the surviving charges. A subgroup H to be identified with the unit must therefore have q(h) = 1 for every h in H. Such a subgroup is called isotropic. Applying the polarization identity to two of its elements shows that b is one on H times H. The converse need not hold. The element f of the four-line theory is an example.

Define H⊥ to consist of the x in A satisfying b(x,h) = 1 for every h in H. Since b is a bicharacter, this is a subgroup. The preceding calculation says H lies inside H⊥ when H is isotropic. For x in H⊥ and h in H the polarization identity gives q(x+h) = q(x). Thus both the twist test and the monodromy test are necessary if the identification is to preserve the twists on the surviving labels.

There is a useful size formula even for a subgroup H that fails the twist test. Sum b(x,h) over all x in A and all h in H. For fixed h the inner sum over A vanishes unless h is zero, by nondegeneracy and the character argument of Chapter 43. Thus the answer is the order of A. In the other order each x in H⊥ contributes the order of H, while all other terms vanish. Consequently the orders of H and H⊥ multiply to the order of A. Applying this twice gives (H⊥)⊥ = H, since the inclusion from right to left holds by symmetry and the orders agree.

Now specialize to P, the plane of two bits. For each nonzero x write L(x) for its subgroup with elements 0 and x. We represent inclusion in this subgroup by the predicate below. The negative sign of a quadratic value or pairing is still encoded by true.
-/

def BrdLine (x y : BrdPlane) : Prop :=
  y = brdZero ∨ y = x

def BrdIsoLine (x : BrdPlane) : Prop :=
  ∀ y, BrdLine x y → brdQuad y = false

/-!

**Exercise 66.1 · Testing isotropy.** Determine the nonzero degrees x of P for which L(x) is isotropic. Include the zero input in the calculation to see which part uses the nonzero requirement.

**Solution.** The quadratic sign at (a,b) is negative only if a and b are both one. The forbidden generator is therefore f. The allowed nonzero choices are e and m, and zero generates the trivial subgroup, which is also isotropic. This check uses the value of q on the generator itself.
-/

theorem brdIsoList : ∀ x : BrdPlane,
    BrdIsoLine x ↔ x = brdZero ∨ x = brdE ∨ x = brdM := by
  unfold BrdIsoLine BrdLine
  decide

/-!

**Proposition 66.2 · Three orthogonal complements.** Every subgroup L(x) for x nonzero in P is its own orthogonal complement.

**Proof.** The pairing of x with itself is positive because the exponent of its sign contains two identical terms. Thus L(x) lies inside its complement. The size formula gives the latter order two. The finite proof tests the defining condition against every element of the line, including for x = f.
-/

theorem brdPerpLine : ∀ x : BrdPlane, x ≠ brdZero →
    ∀ y : BrdPlane,
      (∀ h, BrdLine x h → brdPol y h = false) ↔ BrdLine x y := by
  unfold BrdLine
  decide

/-!

**Exercise 66.3 · The cost of dropping the twist.** Exhibit two representatives in the zero coset of L(f) inside its orthogonal complement whose twists differ.

**Solution.** Choose zero and f. Each pairs trivially with f, and they differ by f. Their twists are one and negative one respectively. Hence the quotient of groups exists and its pairing descends, yet no function on the quotient pulls back to this quadratic form.
-/

theorem brdBadCoset :
    brdPol brdZero brdF = false ∧ brdPol brdF brdF = false ∧
    BrdLine brdF (brdPlus brdZero brdF) ∧
    brdQuad brdZero ≠ brdQuad brdF := by
  unfold BrdLine
  decide

/-!
## A larger experiment

Two independent copies of P give a group of order sixteen. Write a general charge as ((a,b),(c,d)). Multiply the two quadratic signs, and similarly multiply the two crossings. The resulting pairing is nondegenerate because probes supported in one plane at a time detect all four bits. We will condense the subgroup H generated by the diagonal electric charge u = (e,e). Its twist is one. The code uses a second finite enumeration rule to test all pairs of planes.
-/

abbrev BrdPair := BrdPlane × BrdPlane

local instance brdPairs (p : BrdPair → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b : BrdPlane, p (a,b))
    ⟨fun h ⟨a,b⟩ => h a b, fun h a b => h (a,b)⟩

def brdSumPair (x y : BrdPair) : BrdPair :=
  (brdPlus x.1 y.1, brdPlus x.2 y.2)

def brdCrossPair (x y : BrdPair) : Bool :=
  brdCross x.1 y.1 ^^ brdCross x.2 y.2

def brdQPair (x : BrdPair) : Bool := brdCrossPair x x

def brdBPair (x y : BrdPair) : Bool :=
  brdCrossPair x y ^^ brdCrossPair y x

def brdU : BrdPair := (brdE,brdE)

def BrdKeep (x : BrdPair) : Prop := brdBPair x brdU = false

/-!

**Lemma 66.4 · Surviving charges.** The subgroup generated by u is isotropic. A charge survives the monodromy test exactly when its two magnetic bits agree.

**Proof.** The zero charge and u have no magnetic bits set, so their twists are positive. Monodromy against u multiplies the signs belonging to b and d. The result is positive precisely for b = d. There are now eight surviving charges, described by the three independent bits a,b,c.
-/

theorem brdSurvive :
    brdQPair (brdZero,brdZero) = false ∧ brdQPair brdU = false ∧
    ∀ x : BrdPair, BrdKeep x ↔ x.1.2 = x.2.2 := by
  unfold BrdKeep
  decide

/-!
# 67. From a metric quotient to local modules

Continue with an isotropic subgroup H of a finite metric group A. The quotient H⊥/H inherits q from the surviving labels by Chapter 66. Its polarization is nondegenerate. Indeed, a representative x pairing trivially with every survivor lies in (H⊥)⊥ = H. Thus the zero coset is the entire radical. The size formula shows that the order of the new group is the order of A divided by the square of the order of H. One factor accounts for restricting to H⊥. The second accounts for identifying charges inside each coset.

There is also an invariant of this procedure. Sum q on each H-coset in A. On the coset x+H its sum is q(x) times the sum over H of the character b(x,h). This vanishes outside H⊥. Every surviving coset contributes the order of H times its common twist. Thus the old Gauss sum is the order of H times the new one. Dividing each sum by the square root of its group order gives identical normalized sums.

## Coordinates on the quotient

Take the two planes and u of Chapter 66. Every survivor has the form ((a,b),(c,b)). Adding u toggles a and c together. Send this survivor to (a+c,b), using bit addition. The following formulas also define a projection on the full group, but its fibers have the desired meaning only on the surviving subgroup. As a representative of (v,w) choose ((v,w),(0,w)).
-/

def brdProject (x : BrdPair) : BrdPlane :=
  (x.1.1 ^^ x.2.1, x.1.2)

def brdLift (v : BrdPlane) : BrdPair :=
  (v,(false,v.2))

/-!

**Lemma 67.1 · A split projection.** The projection preserves sums and every chosen representative survives and projects back to its input.

**Proof.** Adding two labels before projecting adds their electric bits in a different order, leaving the same parity. The first magnetic bits simply add. A chosen representative repeats the magnetic bit, hence passes the test. Its second electric bit is zero, so projecting restores the original first bit.
-/

theorem brdSection :
    (∀ x y, brdProject (brdSumPair x y) =
      brdPlus (brdProject x) (brdProject y)) ∧
    (∀ v, BrdKeep (brdLift v) ∧ brdProject (brdLift v) = v) := by
  unfold BrdKeep
  decide

/-!

**Theorem 67.2 · Exact fibers.** Two surviving charges project to the same point if and only if they are equal or one is the other plus u.

**Proof.** Equal projections force equal first magnetic bits. Survival forces the second magnetic bits to agree as well. Equal electric sums allow exactly two cases. Both electric bits agree, or both have been toggled. The latter operation is precisely addition of u. Conversely neither choice changes the projection.
-/

theorem brdCosets : ∀ x y : BrdPair, BrdKeep x → BrdKeep y →
    (brdProject x = brdProject y ↔
      y = x ∨ y = brdSumPair x brdU) := by
  unfold BrdKeep
  decide

/-!

**Proposition 67.3 · A stronger descent.** On the surviving charges even the chosen single crossing agrees with the crossing of the projected labels. In particular the quadratic signs agree.

**Proof.** Let the first input have electric bits a,c and the second have common magnetic bit w. The product crossing has sign exponent aw + cw, which is (a+c)w. This is the exponent on the quotient plane. Repeating the same input in both slots gives the assertion about quadratic signs. For general isotropic subgroups the analogous statement about a chosen single crossing requires extra care.
-/

theorem brdDescend : ∀ x y : BrdPair, BrdKeep x → BrdKeep y →
    brdCrossPair x y = brdCross (brdProject x) (brdProject y) ∧
    brdQPair x = brdQuad (brdProject x) := by
  unfold BrdKeep
  decide

/-!
## A calculation with actual modules

Work over the complex numbers in the category of spaces graded by the two planes, with the ordinary associator and product crossing from Chapter 66. Form the algebra B with basis 1 in degree zero and U in degree u, with U squared equal to 1. It is associative by the group law and braided commutative since the crossing of u with itself is positive. Its degree-zero part is one-dimensional. This algebra is separable. A bimodule section of multiplication sends 1 to half the sum of 1 ⊗ 1 and U ⊗ U, and sends U to half the sum of U ⊗ 1 and 1 ⊗ U. These assignments preserve degree, multiply back to the basis vectors, and commute with U acting from either side.

A graded right module M is a family of spaces M(x) with inverse isomorphisms between M(x) and M(x+u) given by multiplication by U. Indeed this is just the module equation for U squared. Decompose by cosets of H, and in each coset choose a basis in one degree. Multiplication by U carries this basis to the opposite degree. Thus every simple module is a free module on one homogeneous generator, supported on a single coset with one line in each degree. Changing the generator to its product with U changes the representative and gives an isomorphic module. There are eight simple modules.

A right module is local if its action is unchanged after the double crossing of the module with B. On degree x and the element U the double crossing contributes the monodromy sign with u. Since the action of U is invertible, locality forces precisely the condition of Lemma 66.4 on each supported degree. The action of the unit gives no further condition. Of the eight simple modules only four are local.

For two local modules take their tensor product over B. The left action on the second factor is induced from its right action by the braiding. In our case each single crossing between u and a survivor has sign positive by Proposition 67.3, because u projects to zero. Thus the balancing relation moves U from one factor to the other with no sign. For simple modules the four pairs of basis vectors reduce to two classes, indexed by the parity of the total number of U factors. They are independent, since multiplication of the two factors in B sends them to its two distinct basis elements after shifting the total degree. This proves that the tensor product is the simple module labeled by the sum of the cosets.

For coherence choose the representatives in Lemma 67.1. They add exactly, so the comparison sending a tensor of two chosen free generators to the chosen generator of the sum respects associativity on three generators. Both unit comparisons use the generator 1. By the displayed balancing relation these checks extend to all basis vectors. The crossing descends as the flip with the projected sign because that sign is constant on each pair of cosets. This realizes the four-line braided category as the category of local modules, including its associator and braiding.
-/

def brdShiftBy (x : BrdPair) (i : Bool) : BrdPair :=
  if i then brdSumPair x brdU else x

/-!

**Exercise 67.4 · Checking the representative calculation.** Verify on degrees that the tensor product of chosen generators, shifted independently by U, belongs to the degree of the chosen sum shifted by the total parity.

**Solution.** The chosen lift adds coordinatewise because it inserts a zero and duplicates one bit. Each application of U translates by u. The sum of two copies of u is zero, leaving the shift indexed by the exclusive or of the two input exponents. This calculation explains why transferring U between the factors preserves total degree.
-/

theorem brdBalanceDegree : ∀ v w : BrdPlane, ∀ i j : Bool,
    brdSumPair (brdShiftBy (brdLift v) i)
      (brdShiftBy (brdLift w) j) =
    brdShiftBy (brdLift (brdPlus v w)) (i ^^ j) := by
  decide

/-!
# 68. Two ways to finish the condensation

An isotropic subgroup L of a finite metric group A is Lagrangian when it equals its own orthogonal complement. By the size formula this is equivalent to the square of its order being the order of A. In particular, a maximal isotropic subgroup need not be Lagrangian. In a semion the trivial subgroup is maximal isotropic because the odd twist is i. The order of the group is two, so it cannot contain a Lagrangian subgroup.

A Lagrangian subgroup reduces the metric quotient to the trivial group. Chapter 67 then forces the normalized Gauss sum of the original group to be one. This necessary test is especially useful for excluding proposed condensations. A semion has normalized sum (1+i) divided by the square root of two. If we take n independent copies, their normalized sums multiply by separation of the finite sum, so the resulting phase is the nth power of a primitive eighth root of unity. The existence of a Lagrangian subgroup then requires n to be divisible by eight. This argument alone gives no construction in the remaining cases.

## A lifting principle

Let H be isotropic and write π for the map H⊥ to H⊥/H. The Lagrangian subgroups of A containing H correspond exactly to the Lagrangian subgroups of this quotient. Indeed, any isotropic L containing H lies inside H⊥. Its image has the same quadratic values on the corresponding cosets, so it is isotropic downstairs. Conversely the full preimage of an isotropic subgroup is isotropic and contains H. These constructions are inverse by the ordinary correspondence for subgroups of a quotient. The order of the preimage is the order of H times the order downstairs. Squaring and using the quotient size formula proves the Lagrangian condition in both directions.

Apply this to the two planes with H generated by u. The quotient is another P by Chapter 67. Its Lagrangian subgroups are exactly the two lines generated by e and m. We should therefore find precisely two Lagrangians containing u among the original sixteen charges. To see their geometry, work out the preimages before reading the next calculation.
-/

def BrdElectric (x : BrdPair) : Prop :=
  x.1.2 = false ∧ x.2.2 = false

def BrdDiagonal (x : BrdPair) : Prop := x.1 = x.2

/-!

**Theorem 68.1 · The two preimages.** On the surviving subgroup, projection to the electric line is equivalent to having both magnetic bits zero. Projection to the magnetic line is equivalent to lying on the diagonal of the two planes.

**Proof.** A projected electric label has second bit zero. The two magnetic bits agree on survivors, so both must vanish. A projected magnetic label has first bit zero, forcing equality of the electric bits. Together with the common magnetic bit this gives two identical planes. Conversely the stated conditions visibly place the projections in the corresponding lines.
-/

theorem brdTwoLifts : ∀ x : BrdPair,
    ((BrdKeep x ∧ BrdLine brdE (brdProject x)) ↔
      BrdElectric x) ∧
    ((BrdKeep x ∧ BrdLine brdM (brdProject x)) ↔
      BrdDiagonal x) := by
  unfold BrdKeep BrdLine BrdElectric BrdDiagonal
  decide

/-!

**Exercise 68.2 · Verifying the Lagrangian property directly.** Check that the diagonal has trivial quadratic form and that a charge pairs trivially with every diagonal charge exactly when it is diagonal.

**Solution.** On a diagonal element the two identical quadratic signs multiply to one. Pairing (x,y) with (z,z) multiplies the signs of b(x,z) and b(y,z). Their product is b(x+y,z). It is positive for every z precisely when x+y vanishes by nondegeneracy of P. In this group that says x = y. Thus the diagonal is its own complement.
-/

theorem brdDiagonalTest :
    (∀ x : BrdPlane, brdQPair (x,x) = false) ∧
    ∀ p : BrdPair,
      ((∀ z : BrdPlane, brdBPair p (z,z) = false) ↔
        BrdDiagonal p) := by
  unfold BrdDiagonal
  decide

/-!
## A different subgroup tests the multiplication

The two lifted subgroups above admit the ordinary group multiplication on their graded lines. For the electric subgroup the single crossing is positive throughout, and on the diagonal two equal crossing signs cancel. It is tempting to infer that every isotropic subgroup has identically positive single crossings in the chosen coordinates. Here is a test of that inference.

Swap the electric and magnetic coordinates by σ(a,b) = (b,a). Its graph K consists of (x,σx). Since σ preserves sums, K is a subgroup of order four. The two quadratic signs coincide and their product is positive, so the size criterion makes K Lagrangian. On a pair of graph elements labeled by x = (a,b) and y = (c,d), however, the crossing exponent is ad + bc. Take x = e and y = m. The resulting crossing is negative. Multiplication with every structure constant equal to one would therefore fail braided commutativity.
-/

def brdGraph (x : BrdPlane) : BrdPair := (x,(x.2,x.1))

/-!

**Example 68.3 · A nontrivial crossing on an isotropic graph.** The graph has positive twists but the crossing of the two stated generators is negative.

**Proof.** Interchanging the two bits of x leaves their product unchanged, and adding this product to itself modulo two gives zero. The graph pair for e,m contributes one negative crossing from the first plane and one positive crossing from the second. Their product is negative.
-/

theorem brdGraphTest :
    (∀ x, brdQPair (brdGraph x) = false) ∧
    brdCrossPair (brdGraph brdE) (brdGraph brdM) = true := by
  decide

/-!
Choose one basis vector U(x) in each graph degree. For the product U(x) U(y) take U(x+y) multiplied by the sign of exponent ad. This exponent is exactly the original crossing rule on the first plane. It vanishes whenever either input is zero, so U(0) is a unit. We check the remaining two equations explicitly.

**Exercise 68.4 · Repairing multiplication.** Verify associativity of this signed product and show that applying the graph crossing before multiplication leaves the product unchanged.

**Solution.** For associativity the two exponents are the sum of the exponents on (x,y) and (x+y,z), or on (y,z) and (x,y+z). Bilinearity gives the same three pair contributions on both sides. For braided commutativity the crossing contributes ad + bc and the reversed multiplication contributes cb. The latter two terms cancel modulo two, leaving ad. The proof checks the two sign identities. Degree matching in both identities follows from the group law.
-/

theorem brdGraphProduct : ∀ x y z : BrdPlane,
    (brdCross x y ^^ brdCross (brdPlus x y) z) =
      (brdCross y z ^^ brdCross x (brdPlus y z)) ∧
    brdCross x y =
      (brdCrossPair (brdGraph x) (brdGraph y) ^^ brdCross y x) := by
  decide

/-!
## A final comparison

We found exactly two Lagrangians containing u. The graph K does not contain u, because σ sends e to m. Its existence leaves the lifting argument intact and illustrates why the initial choice of H matters. A second lesson concerns which data a calculation uses. The quadratic form suffices to test isotropy. An actual multiplication on the direct sum of lines must also account for the chosen crossing and associator.

There is a general way to see the diagonal construction. Pair any metric group (A,q) with its reverse, using the reciprocal quadratic form on the second copy. The diagonal in the product is isotropic and has the correct order to be Lagrangian. More generally, for any isotropic H in A, put the reverse of A beside the reduced group H⊥/H. Take the subgroup of pairs (x,πx) with x in H⊥. The two quadratic values cancel by the definition of the quotient. Its order is the order of H⊥, whose square is precisely the order of the product. This gives a Lagrangian witness relating a theory to its reduction. Such witnesses underlie Witt equivalence of metric groups.

In our sixteen-charge calculation the first reduction retained eight charges and paired them into four classes. The next choice absorbs either the electric line or the magnetic line of that four-charge quotient. The former lifts to a pair of independent electric lines. The latter lifts to the diagonal. Both end with the same one-element quotient, by different identifications of the original simple objects.
-/

/-!
# 69. Projective covers for a group of order two

Return to the field k of two elements and the group with generator s of order two. In Chapter 18 we saw a representation P on a plane which maps onto a trivial line S without admitting an equivariant section. This time we ask how efficiently a projective representation can cover an arbitrary module. We will end the seminar by computing exactly which information survives in each of two Grothendieck rings.

Put t equal to s minus the identity in the group algebra. Then t squared vanishes since s squared is the identity and two is zero. The elements one and t form a basis, so the group algebra is the polynomial algebra on t modulo its square. Giving a finite dimensional representation is the same as giving a vector space V with a linear operator T satisfying T squared equal to zero. The inverse construction lets s act as the identity plus T. Morphisms commute with these operators.

## A basis adapted to a square-zero map

Take a basis of the image of T consisting of b vectors uᵢ. Choose preimages vᵢ of the uᵢ. The image lies in the kernel, so extend the uᵢ to a basis of the kernel by adding vectors wⱼ. Let a count the added vectors. The combined list of u, v and w vectors is independent. Apply T to a proposed dependence to see that every coefficient of a v vanishes, then use independence in the kernel. The list also spans. For any given vector subtract a combination of the v vectors with the same image under T. The remainder is in the kernel.

Each pair uᵢ,vᵢ spans a copy of the plane P with T taking vᵢ to uᵢ and killing uᵢ. Each w vector gives a copy of S. Thus every object is a sum of a copies of S and b copies of P. The number b is the rank of T and a is the dimension of its kernel modulo its image. Both are intrinsic, so these multiplicities are unique. In particular S is the only simple, while P is indecomposable since a sum of two trivial lines would have T zero.

On the plane of Chapter 18 the operator T is the quotient map followed by the inclusion. We retain the coordinates used there, with the first coordinate along u.
-/

def fusRad (x : LinPlane) := linIncl (linQuot x)

/-!

**Lemma 69.1 · The nilpotent part.** Adding the input to its translate gives the indicated operator, and applying that operator twice gives zero.

**Proof.** The two first coordinates add to the original second coordinate. The two second coordinates cancel. The result has zero second coordinate, so the next application is zero.
-/

theorem fusShearDifference (x : LinPlane) :
    (xor (linJordan x).1 x.1, xor (linJordan x).2 x.2) =
      fusRad x ∧ fusRad (fusRad x) = (false,false) := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

/-!
## Minimality of a cover

Recall that an object is projective if its arrows to a quotient lift across the quotient map. The module P is free of rank one, with generator v corresponding to one and u corresponding to t. A map out of P is specified by any choice of image for v, since the image of u is then forced by T. Lifting this one vector proves projectivity. Finite sums of P are projective by lifting separately on each summand. Conversely a summand of a projective is projective, since we can precompose with the projection, lift and then restrict along the inclusion. Chapter 18 ruled out projectivity of S. Our decomposition thus detects all projectives.

A projective cover of M is a surjection from a projective Q to M whose restriction to no proper submodule of Q is surjective. For P mapping to S, a submodule mapping onto S must contain a vector with second coordinate one. Applying T gives u. These two vectors span P. The next calculation isolates the part that forces the kernel into any such submodule.

**Exercise 69.2 · A compulsory vector.** Let H be a predicate on the plane stable under T. Suppose H holds on a vector mapping to one in the quotient. Prove that H contains the first basis vector.

**Solution.** Apply stability to the given vector. Its image under T is precisely the first basis vector, independently of its first coordinate. The predicate need not even be closed under sums for this step.
-/

theorem fusMustContain (H : LinPlane → Prop)
    (stable : ∀ x, H x → H (fusRad x))
    (hit : ∃ x, H x ∧ linQuot x = true) :
    H (linIncl true) := by
  obtain ⟨x,hx,eq⟩ := hit
  have image := stable x hx
  unfold fusRad at image
  rw [eq] at image
  exact image

/-!
For an object M of multiplicities (a,b) take a plus b copies of P. Map the first a by the quotient onto the simple summands and the remaining b by the identity onto the projective summands. The induced map from Q modulo TQ to M modulo TM is an isomorphism. If H is a submodule mapping onto M, then Q equals H plus TQ. Applying T gives TQ equal to TH because T squared is zero. Hence TQ lies in H and the original equality forces H to be Q. This proves the cover property.

There is also a useful test by endomorphisms. If an endomorphism f of a cover satisfies qf = q for its quotient map q, then its image maps onto the target. Minimality forces f to be surjective, hence invertible by finite dimension. Any two covers admit maps in both directions over the target by projectivity. Their two composites are invertible by the test just proved, so the comparison maps are isomorphisms. The isomorphism need not be unique.
-/

def fusLiftBit (c : Bool) (x : LinPlane) : LinPlane :=
  (xor x.1 (c && x.2), x.2)

/-!

**Proposition 69.3 · Two automorphisms over S.** For either coefficient c the indicated shear commutes with T, preserves the quotient and is its own inverse.

**Proof.** Both composites with T send the first output to the original second coordinate and the second output to zero. The quotient sees only that unchanged second coordinate of the shear. Performing the shear twice adds the same multiple twice, which cancels.
-/

theorem fusOverSimple (c : Bool) (x : LinPlane) :
    fusRad (fusLiftBit c x) = fusLiftBit c (fusRad x) ∧
    linQuot (fusLiftBit c x) = linQuot x ∧
    fusLiftBit c (fusLiftBit c x) = x := by
  rcases x with ⟨a,b⟩
  cases c <;> cases a <;> cases b <;> decide

/-!

**Exercise 69.4 · Failure of uniqueness.** Separate the two automorphisms by one input and show that they agree on the entire kernel of the quotient.

**Solution.** The generator v has second coordinate one and thus feels the extra term. On the kernel that coordinate is zero, so the added term vanishes for either coefficient. In fact these exhaust the possibilities because the image of v can be any lift of one and determines the module map.
-/

theorem fusTwoLifts :
    fusLiftBit false ≠ fusLiftBit true ∧
    ∀ x, linQuot x = false →
      fusLiftBit false x = fusLiftBit true x := by
  constructor
  · intro h
    have e := congrFun h (false,true)
    contradiction
  · rintro ⟨a,b⟩ h
    change b = false at h
    subst b
    cases a <;> decide

/-!
# 70. A Cartan matrix with one entry

The Grothendieck group defined by exact sequences records the composition factors of an object. Projective covers give a second way to count them. If the simple objects are indexed by i and their projective covers by the same labels, the Cartan matrix has entry in row i and column j equal to the multiplicity of simple i among the composition factors of cover j. In the present category its only entry is two, by the exact sequence of Chapter 18.

The number two has a second interpretation. Since P is free on one generator, maps from P to M correspond linearly to arbitrary vectors of M. Their dimension equals the length of M, since all composition factors are one dimensional. Setting M equal to P recovers the Cartan entry as an endomorphism dimension. Maps from S instead detect only the kernel of T. Thus these two test objects see different aspects of an extension.

## Two probes for an arbitrary object

Represent the multiplicities of S and P by a pair of natural numbers. In the formulas below the first probe counts the dimension of maps out of S and the second counts the dimension of maps out of P. The first probe also counts the copies of P needed for the projective cover, because each indecomposable requires exactly one generator.
-/

def fusSocle (m : Mult) := m.1 + m.2
def fusLength (m : Mult) := m.1 + 2*m.2

def fusMaps (m n : Mult) :=
  m.1 * fusSocle n + m.2 * fusLength n

/-!

**Proposition 70.1 · Recovering the summands.** Knowing both probe dimensions determines the pair of multiplicities.

**Proof.** Subtract the first reading from the second to recover the number of projective planes. Subtract that count from the first reading to obtain the number of trivial lines. Equivalently, use cancellation in the two linear equations.
-/

theorem fusBothProbes (m n : Mult)
    (h : fusSocle m = fusSocle n)
    (k : fusLength m = fusLength n) : m = n := by
  unfold fusSocle at h
  unfold fusLength at k
  apply Prod.ext <;> omega

/-!

**Exercise 70.2 · A Hom table.** Read the dimensions of all four Hom spaces between S and P. Locate the Cartan entry and explain why the other three are one.

**Solution.** The maps from S to either object are specified by one vector in its one-dimensional fixed subspace. A map from P to S chooses any vector of the line. A map from P to P chooses any vector of the plane and has two parameters.
-/

theorem fusHomTable :
    fusMaps (1,0) (1,0) = 1 ∧ fusMaps (1,0) (0,1) = 1 ∧
    fusMaps (0,1) (1,0) = 1 ∧ fusMaps (0,1) (0,1) = 2 := by
  decide

/-!

**Exercise 70.3 · Which readings are possible?** Given natural numbers u and v, find the necessary and sufficient inequalities for them to be the first and second readings of one object.

**Solution.** Every summand contributes one to the first reading and either one or two to the second. Thus u is at most v and v at most twice u. Conversely use twice u minus v trivial lines and v minus u projective planes. The inequalities make both subtractions exact.
-/

theorem fusProbeRange (u v : Nat) :
    (∃ m, fusSocle m = u ∧ fusLength m = v) ↔
      u ≤ v ∧ v ≤ 2*u := by
  constructor
  · rintro ⟨m,h,k⟩
    unfold fusSocle at h
    unfold fusLength at k
    omega
  · intro h
    refine ⟨(2*u-v,v-u), ?_⟩
    simp only [fusSocle, fusLength]
    omega

/-!
## A resolution that repeats forever

The kernel of the projective cover of S is another copy of S. To resolve it, repeat the cover and then include its image into the preceding plane. This gives the map T from P to P at each positive step. We have a projective resolution with one copy of P in every nonnegative degree and augmentation the quotient P to S. Its exactness in positive degrees says that the image of T equals the kernel of T.

**Lemma 70.4 · Exactness in every positive degree.** A vector is hit by T precisely when it is killed by T.

**Proof.** Applying T twice gives zero. Conversely a vector killed by T has second coordinate zero, and we can use its first coordinate as the second coordinate of a preimage. The same calculation applies at each copy of the plane.
-/

theorem fusPeriodic (x : LinPlane) :
    (∃ y, fusRad y = x) ↔ fusRad x = (false,false) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact (fusShearDifference y).2
  · rcases x with ⟨a,b⟩
    intro h
    have hb : b = false := congrArg Prod.fst h
    subst b
    exact ⟨(false,a),rfl⟩

/-!
Apply Hom into S to this resolution. Every arrow f from P to S kills T since it intertwines T with zero. All differentials in the resulting cochain complex therefore vanish. Each term is one dimensional, so the cohomology giving Ext in degree n from S to S has dimension one for every nonnegative n. Applying Hom into P instead gives the repeating differential T on the image of the generator. Its positive-degree cohomology vanishes by the same image and kernel computation.

The Cartan matrix was only one by one. Its size gives no bound on the length of a projective resolution. Indeed a finite resolution of S would force the groups Ext from S to S in sufficiently high degrees to vanish. The projective cover of an arbitrary object has kernel consisting of one trivial line per initial S summand. Thus the repeated part of its resolution is controlled by the number of those summands.
-/

/-!
# 71. Two rings for one tensor category

Consider the following experiment. Choose an unknown representation M of the group of order two in characteristic two. A colleague lets us tensor it with any projective object and inspect the isomorphism class of the answer. Can all those observations together distinguish M from every other object? In a semisimple category we could test with the unit, which is projective there. Here the choice of test objects is more restrictive.

## Absorbing an action into the regular factor

Use the exchange basis of the regular plane P indexed by the two group elements. On P tensor M the generator s swaps the two positions and applies the action of s to each vector of M. Change coordinates by leaving the first copy of M alone and applying s to the second. This is an involution, and in these coordinates the generator simply swaps the two copies. Choosing any vector space basis of M now exhibits the result as a direct sum of as many regular planes as the dimension of M.

The calculation also explains why the regular representation works for an arbitrary finite group. On a pure tensor with basis index g replace the vector in the second factor by its translate under the inverse of g. After acting diagonally by h the new index is hg and the changed vector is acted on by the inverse of hg followed in the product by h. These cancel to the inverse of g. Thus left translation on the first index carries the entire action. The inverse change acts by g on the vector at index g.
-/

def fusAbsorb {U : Type} (s : U → U) (p : U × U) :=
  (p.1,s p.2)

def fusDiagonal {U : Type} (s : U → U) (p : U × U) :=
  (s p.2,s p.1)

/-!

**Proposition 71.1 · Untwisting the swap.** For any involution s, the change of coordinates is its own inverse and intertwines the diagonal operation with the plain swap.

**Proof.** Two changes apply s twice on the second entry. For the intertwining identity the diagonal operation followed by the change gives the translate of the second entry and the original first entry. Changing first and swapping gives those same entries in that order.
-/

theorem fusAbsorptionLaw {U : Type} (s : U → U)
    (hs : ∀ x, s (s x) = x) (p : U × U) :
    fusAbsorb s (fusAbsorb s p) = p ∧
    fusAbsorb s (fusDiagonal s p) = Prod.swap (fusAbsorb s p) := by
  rcases p with ⟨x,y⟩
  simp [fusAbsorb, fusDiagonal, hs]

/-!
Represent M by (a,b) as before, and a second object by (c,e). Tensoring two simple lines gives a simple line. A line and a plane give a plane in either order. A pair of planes contributes two planes by absorption. Distribution gives the next formula. The order of the two entries remains simple first and projective second.
-/

def fusModuleProduct (m n : Mult) : Mult :=
  (m.1*n.1, m.1*n.2 + m.2*n.1 + 2*m.2*n.2)

/-!

**Exercise 71.2 · All projective tests.** Multiply a sum of b projective planes by an arbitrary object. Show that two objects give identical answers for every b exactly when their lengths agree.

**Solution.** One plane yields a number of planes equal to the length of the other factor, so b planes multiply that number by b. Equal lengths therefore suffice. Conversely take b equal to one and compare second entries. For instance the plane and the sum of two trivial lines produce identical answers in every test.
-/

theorem fusProjectiveTests (m n : Mult) :
    (∀ b, fusModuleProduct (0,b) m =
        fusModuleProduct (0,b) n) ↔ fusLength m = fusLength n := by
  have formula (b : Nat) (p : Mult) :
      fusModuleProduct (0,b) p = (0,b * fusLength p) := by
    simp only [fusModuleProduct, fusLength, Nat.zero_mul,
      Nat.zero_add, Nat.mul_add]
    rw [Nat.mul_comm 2 b, Nat.mul_assoc]
  constructor
  · intro h
    have test := h 1
    rw [formula, formula, Nat.one_mul, Nat.one_mul] at test
    exact congrArg Prod.snd test
  · intro h b
    rw [formula, formula, h]

/-!

**Proposition 71.3 · The dimension survives.** The length of the product equals the product of the lengths.

**Proof.** Each mixed product contributes a plane of length two. The plane times plane contribution has length four, matching the product of the two lengths. The remaining simple pairs each contribute one. Distribute to obtain the formula.
-/

theorem fusLengthProduct (m n : Mult) :
    fusLength (fusModuleProduct m n) = fusLength m * fusLength n := by
  simp only [fusLength, fusModuleProduct, Nat.mul_add, Nat.add_mul]
  ac_rfl

/-!
## Split relations and exact relations

The split Grothendieck ring has the direct sum relations alone. Chapter 69 gives a free additive basis S and P, since the two indecomposable counts are additive and classify objects. Multiplication is induced by the tensor product. Writing one for S and p for P, we obtain the integer polynomial ring in p modulo p squared minus twice p. The relation reduces every polynomial to a linear combination of one and p. Independence follows from the two counts.

The ordinary Grothendieck ring imposes the relation for every short exact sequence. In particular p becomes two by the nonsplit sequence of Chapter 18. The resulting ring is the integers, since length is additive in exact sequences and sends S to one. There is no further relation. On the projective side the additive group generated by projectives under direct sums is free on P. Its map to the ordinary group is multiplication by two in the chosen bases. This is precisely the Cartan matrix of Chapter 70. Its cokernel has order two.

Two evaluations of the split ring are worth keeping together. At p equal to two we obtain ordinary length. At p equal to zero we count the trivial summands in a direct decomposition. Both are multiplicative, but the latter fails additivity on the nonsplit exact sequence. For a virtual class with integer coefficients a and b the combined readings are a and a plus twice b.
-/

def fusReadings (m : Int × Int) : Int × Int :=
  (m.1,m.1+2*m.2)

/-!

**Theorem 71.4 · The image of the two readings.** The combined function on virtual classes is injective. Its image consists of exactly the pairs whose entries differ by an even integer.

**Proof.** The first entry determines the simple coefficient. The difference of the two entries determines twice the projective coefficient, which determines the coefficient itself. Conversely for any pair with difference twice b choose that b and use the first reading as the simple coefficient.
-/

theorem fusSplitImage (x y : Int) :
    ((∃ m, fusReadings m = (x,y)) ↔ ∃ b, y - x = 2*b) ∧
    (∀ p q, fusReadings p = fusReadings q → p = q) := by
  constructor
  · constructor
    · rintro ⟨⟨a,b⟩,h⟩
      simp only [fusReadings, Prod.mk.injEq] at h
      exact ⟨b, by omega⟩
    · rintro ⟨b,h⟩
      exact ⟨(x,b), Prod.ext rfl (show x+2*b = y by omega)⟩
  · intro p q h
    simp only [fusReadings, Prod.mk.injEq] at h
    apply Prod.ext <;> omega

/-!

**Exercise 71.5 · A distinction that cannot descend.** Compare the two readings on a plane and two trivial lines. Which reading can be computed solely from the projective tests?

**Solution.** The split simple count is zero for the plane and two for the sum of lines. Both lengths are two. The projective tests recover exactly length by Exercise 71.2, so no combination of their answers can recover the first reading.
-/

theorem fusTestLimit :
    fusReadings (0,1) = (0,2) ∧ fusReadings (2,0) = (2,2) ∧
    ∀ b, fusModuleProduct (0,b) (0,1) =
      fusModuleProduct (0,b) (2,0) := by
  exact ⟨rfl,rfl,(fusProjectiveTests _ _).mpr rfl⟩

/-!
We can now answer the opening question precisely. Tensoring with every projective recovers the ordinary class and loses exactly the distinction between different decompositions of a fixed length. In contrast, the dimensions of maps from S and from P together recover the object up to isomorphism. The choice of operation in a test matters as much as the list of objects available to perform it.
-/

/-!
# 72. What survives a change of description?

Return to the two boxes in the introduction. If a calculation returns only the number of copies of each simple in a product, it cannot see the minus sign on the odd triple. Yet that sign can decide whether the entire theory admits an ordinary vector space realization with a compatible tensor product. There is a useful order in which to ask a new example questions.

**Start with objects.** Decide whether you are recording direct summands or composition factors. The projective module of dimension two in Chapter 71 and the sum of two lines have the same class for exact sequences. A map from the simple module can still distinguish them.

**Then choose bases for maps.** When a tensor product contains several copies of the same simple, the associator acts on a multiplicity space. Write down its source and target bases separately. A coordinate change on an intermediate tensor product appears in adjacent matrices and cancels in a composite. An equation between complete routes, such as the Fibonacci pentagon, survives those coordinate changes.

**Finally choose a test category.** The regular action recovers right tensoring in reversed order. The one-simple action of a graded category recovers representations. In the center we let each object of the category serve as a test. The difference between testing on a unit and testing on every object explains how two central objects can have the same underlying line.

## Reading guide

The chapter numbers in this guide refer to the present book. Section and theorem numbers in cited works refer to the linked versions.

**Chapters 1–18.** For the general coherence theorem with units see Theorem 1.9.1 in Pavel Etingof, Shlomo Gelaki, Dmitri Nikshych and Viktor Ostrik, [Tensor Categories, MIT lecture notes](https://math.mit.edu/~etingof/tenscat1.pdf). Sections 1.10 and 1.13 treat duality and exactness. The notes use both left and right duals. Check the order of evaluation before transferring a formula.

Peter Selinger, [A survey of graphical languages for monoidal categories](https://arxiv.org/abs/0908.3347), explains which diagram deformations are justified by different structures. Use this to compare the snake, the braid relation and the two closures of a strand. Those pictures require different hypotheses.

**Chapters 19–44.** For a systematic treatment see Etingof, Gelaki, Nikshych and Ostrik, [Tensor Categories](https://math.mit.edu/~etingof/egnobookfinal.pdf), AMS, Mathematical Surveys and Monographs 205, 2015. Read Chapters 3 and 4 for positive dimension and fusion categories. Compare Sections 2.3 and 8.4 for graded and braided pointed examples. Sections on modular categories in Chapter 8 give the general setting for the small matrices computed here.

Viktor Ostrik, [Fusion categories of rank 2](https://arxiv.org/abs/math/0203255), gives the classification used in Chapter 31. Compare Section 2.5 with the two roots of the quadratic coefficient equation in Chapter 29. The obstruction for larger parameters also uses structure results from the paper. The arithmetic inequality at the end of our argument alone cannot exclude a categorification.

For the broader finiteness and rigidity questions see Pavel Etingof, Dmitri Nikshych and Viktor Ostrik, [On fusion categories](https://arxiv.org/abs/math/0203060). In this context rigidity against deformations has a different meaning from existence of dual objects.

**Chapters 45–57.** Begin with Viktor Ostrik, [Module categories, weak Hopf algebras and modular invariants](https://arxiv.org/abs/math/0111139). Read Chapter 7 of the AMS book for internal Homs, duals of module categories and the center. Our test object enters on the left, as in Section 7.13. A text placing the test on the right may require inverting the crossing before comparing action formulas.

**Chapters 58–62.** See Theorems 1.21.3 and 1.22.11 of the MIT notes for finite reconstruction with a fiber functor. Section 1.24 includes examples of Hopf algebras. To compare conventions in the four-dimensional example, interchange the two tensor factors of the coproduct.

**Chapters 63–71.** For the adjacent projections, first reproduce the two small Fibonacci matrices from Chapters 29 and 30. For the metric quotients see Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Viktor Ostrik, [On braided fusion categories I](https://arxiv.org/abs/0906.0620), especially the appendix on metric groups. For the role of projective objects beyond semisimplicity read Pavel Etingof and Viktor Ostrik, [Finite tensor categories](https://arxiv.org/abs/math/0301027).

## Subject index by chapter

**A–C.** Action on a category, 48–52. Algebra object, 45–47, 50, 67–68. Antipode, 59–62. Associator, 1, 6–8, 28–35. Balanced tensor product, 47. Bialgebra, 58, 61. Bicharacter, 37–43. Braiding, 37–44, 53–57. Cartan matrix, 70–71. Centralizer of an element, 54–56. Character, 25, 43, 56–57. Coherence, 1, 6–8. Condensation, 66–68. Convolution, 32, 59.

**D–H.** Dimension, 5, 15, 23, 26–27, 31, 55–57. Double crossing, 41–44, 57. Drinfeld center, 53–57. Dual of a module category, 51–52. Dual object, 2, 12–15, 31, 36, 59. Exactness, 9, 13, 18, 69–71. Fiber functor, 5, 26, 31, 36, 61. Fibonacci rule, 3–5, 26–31, 63–65. Frobenius reciprocity, 21. Frobenius–Perron dimension, 23–24. Gauge, 34–35, 49. Grading, 24, 32–36, 54. Grothendieck group, 19–20, 71. Half-braiding, 53–54. Hexagon, 37–40. Hopf algebra, 58–62.

**I–P.** Internal Hom, 50. Invertibility, 4, 24, 48. Isotropic subgroup, 66–68. Jones projection, 63–65. Lagrangian subgroup, 68. Lie algebra, 60. Maschke averaging, 17–18. Module functor, 51–52. Monoidal functor, 8, 34, 36. Naturality, 6, 8, 53, 61. Nondegeneracy, 41–44, 57. Pentagon, 1, 6–7, 30, 33, 49. Pivotal structure, 15. Projective cover, 69–70.

**Q–Z.** Quadratic form, 42, 66–68. Rank two, 26–31, 35–39. Reconstruction, 61. Semion, 39, 44. Simple object, 17, 19, 55. Stabilizer, 49, 55. Sweedler algebra, 62. Symmetric group, 25, 52, 56. Temperley–Lieb algebra, 63–65. Trace, 15, 57. Transparency, 41, 53, 57. Twist, 42–44. Universal property, 10, 46–47, 50. Yetter–Drinfeld module, 54.
-/

end F25
