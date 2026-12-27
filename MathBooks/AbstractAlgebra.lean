import Std

namespace MathBooks.AbstractAlgebra

/-!
# Abstract Algebra

[Open book](books/AbstractAlgebra.pdf#page=1) · [Reading routes](books/AbstractAlgebra.pdf#page=2)

A clock shows 7. A second dial reports only the remainder after division
by 3. It shows 1. Which other hours could the first clock have shown?
The cover gives a picture of the answer. Lessons 4–6 explain why the
same pattern appears whenever a map respects a group operation.

Reading routes. Start with sets, functions and integer arithmetic.
For symmetry, read 1–7. For divisibility, take 8–10. For rational pairs
and projections, follow 11–14. After 1–7, study affine actions in 15–16
and matrices in 17–18. Lesson 17 also uses the integer steps from 16.

Notation. Read {lit}`∀` as “for every”, {lit}`∃` as “there exists” and
{lit}`↔` as an instruction to prove both directions. Try each problem
before opening the hint. The final index links each proof to its page.
-/

/-!
## 1. Undoing a product

[Page 3](books/AbstractAlgebra.pdf#page=3)

A group consists of a set, an associative product, an identity on both sides
and a two-sided inverse for each element. We write products in order. A factor
on the left must be removed from the left. For integers under addition
read the product as a sum, the symbol 1 as zero and inversion as negation.
Undoing addition of a then means adding negative a on the left.

Scope. All groups here may be infinite and the product need not commute.
-/

class Group (G : Type) extends Mul G, One G, Inv G where
  assoc (x y z : G) : x * y * z = x * (y * z)
  unitL (x : G) : 1 * x = x
  unitR (x : G) : x * 1 = x
  invL (x : G) : x⁻¹ * x = 1
  invR (x : G) : x * x⁻¹ = 1

open Group
variable {G H : Type} [Group G] [Group H]

/-!
Lemma. Left multiplication by the inverse of {lit}`a` undoes left multiplication by {lit}`a`.

Proof. Write {lit}`a⁻¹(ax) = (a⁻¹a)x = 1x = x`. Associate the first two factors. Their product is the identity by
the left inverse law. The left identity law then returns the argument.
-/

theorem undo (a x : G) : a⁻¹ * (a * x) = x := by
  rw [← assoc, invL, unitL]

/-!
Theorem. A common left factor can be cancelled in an equality.

Proof. Multiply the equality on the left by the inverse of the common
factor. Use the lemma on both sides to recover the original inputs.
-/

theorem cancelL (a : G) {x y : G} (h : a * x = a * y) : x = y := by
  rw [← undo a x, h, undo]

/-!
Exercise. Prove that the only element equal to its square is the identity.

Hint. Supply a right identity on the shorter side.

Solution. Write the equation as {lit}`x * x = x * 1`. Cancelling the first
factor gives the desired identity. Conversely the identity law gives the
equation when the element is the identity.
-/

theorem idempotent (x : G) : x * x = x ↔ x = 1 := by
  constructor
  · intro h
    exact cancelL x (h.trans (unitR x).symm)
  · intro h
    rw [h, unitL]

/-!
Example. A switch has two moves, leave and flip. Two flips restore the
starting state. With composition as product these moves form a group
and each move is its own inverse.

Proof. Encode leave by false and flip by true. The combined move flips
exactly when the bits differ. The two rows of the product table are
therefore (leave, flip) and (flip, leave). The diagonal gives the inverse
law. In either bracketing of three moves the result flips precisely for
one or three flips. The eight possible triples check associativity.
-/

structure Switch where
  bit : Bool

instance switchGroup : Group Switch where
  mul x y := ⟨x.bit ^^ y.bit⟩
  one := ⟨false⟩
  inv x := x
  assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    cases a <;> cases b <;> cases c <;> rfl
  unitL := by rintro ⟨a⟩; cases a <;> rfl
  unitR := by rintro ⟨a⟩; cases a <;> rfl
  invL := by rintro ⟨a⟩; cases a <;> rfl
  invR := by rintro ⟨a⟩; cases a <;> rfl

theorem flipTwice (a : Switch) : a * a = 1 := invL a

/-!
Exercise. Solve {lit}`a * x = b` in an arbitrary group and prove uniqueness.

Hint. Which side of the unknown contains the coefficient?

Solution. Multiply on the left by the inverse of a. The lemma forces x
to be the product of that inverse with b. In the other direction,
substitute this candidate and associate the two inverse factors first.
-/

theorem solveLeft (a x b : G) : a * x = b ↔ x = a⁻¹ * b := by
  constructor
  · intro h
    rw [← h, undo]
  · intro h
    rw [h, ← assoc, invR, unitL]

/-!
## 2. Reversing the order of factors

[Page 5](books/AbstractAlgebra.pdf#page=5)

Scope. These are identities in a group. No assumption on the order of
any element is needed.

Lemma. If {lit}`a * b = 1`, then {lit}`b` is the specified inverse of {lit}`a`.

Proof. Both candidates give the same result when multiplied on the left
by {lit}`a`. Cancel this shared factor.
-/

theorem inverseUnique {a b : G} (h : a * b = 1) : b = a⁻¹ :=
  cancelL a (h.trans (invR a).symm)

/-!
Theorem. Taking the inverse of a product reverses its factors.

Proof. Multiply the product by the proposed inverse. Reassociate until
the second factor and its inverse are adjacent, remove them, then remove
the first factor and its inverse. Uniqueness identifies the candidate.
-/

theorem reverseProduct (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  symm
  apply inverseUnique
  rw [assoc, ← assoc b, invR, unitL, invR]

/-!
Workshop. Suppose every element is its own inverse. Show that the group
is commutative.

Hint. Apply the hypothesis to a product as well as to its factors.

Solution. Replace the product by its inverse. The product rule reverses
the factors, and each individual inverse is the element itself.
-/

theorem involutionsCommute (h : ∀ a : G, a⁻¹ = a) (a b : G) :
    a * b = b * a := by
  calc
    a * b = (a * b)⁻¹ := (h _).symm
    _ = b * a := by rw [reverseProduct, h b, h a]

/-!
Example. The two switch moves commute, even though we never put
commutativity into the definition of a group.

Proof. The inverse operation on switches returns its input. Apply the
workshop result with this identity for every switch.
-/

theorem switchCommutes (a b : Switch) : a * b = b * a :=
  involutionsCommute (fun _ => rfl) a b

/-!
Exercise. Derive cancellation on the right without commuting any factors.

Hint. Compare the inverses of the two products.

Solution. The product rule moves the common right factor to the left.
Cancel its inverse. Inverting the resulting equality returns the original
two elements, since each is a right inverse of its own inverse.
-/

theorem cancelR (a : G) {x y : G} (h : x * a = y * a) : x = y := by
  have e := congrArg (fun z : G => z⁻¹) h
  simp only [reverseProduct] at e
  have k := cancelL _ e
  calc
    x = (x⁻¹)⁻¹ := inverseUnique (invL x)
    _ = (y⁻¹)⁻¹ := by rw [k]
    _ = y := (inverseUnique (invL y)).symm

/-!
Example. Two moves that are individually their own inverses need
not commute. Number three positions 1, 2 and 3. Let a swap the first
two and let b swap the last two. Read compositions from right to left.

Proof. Each swap undoes itself, as a check at each position shows.
Starting at 1, doing b then a ends at 2, whereas doing a then b ends
at 3. In particular the workshop hypothesis must include all products.
-/

inductive Place where
  | first | second | third
  deriving DecidableEq

open Place

def leftSwap : Place → Place
  | first => second
  | second => first
  | third => third

def rightSwap : Place → Place
  | first => first
  | second => third
  | third => second

theorem swapOrder :
    (∀ x, leftSwap (leftSwap x) = x ∧ rightSwap (rightSwap x) = x) ∧
    leftSwap (rightSwap first) ≠ rightSwap (leftSwap first) := by
  constructor
  · intro x
    cases x <;> exact ⟨rfl, rfl⟩
  · decide

/-!
## 3. Recognizing subgroups

[Page 7](books/AbstractAlgebra.pdf#page=7)

A predicate describes a subset by saying which elements belong to it.
It defines a subgroup if it contains the identity and is closed under
products and inverses.

The empty set passes a test about every pair of its members because
there is no pair to check. We will need one actual member to get started.
For instance the multiples of six contain zero and 6m − 6n = 6(m − n).

Scope. The subgroup test requires nonemptiness. Its converse recovers both conditions.
-/

structure Subgroup (S : G → Prop) : Prop where
  unit : S 1
  prod : ∀ {a b}, S a → S b → S (a * b)
  inverse : ∀ {a}, S a → S a⁻¹

/-!
Lemma. The inverse of the inverse is the original element.

Proof. Multiplying the inverse by the original on the right gives the
identity. Apply uniqueness to this product.
-/

theorem inverseTwice (a : G) : (a⁻¹)⁻¹ = a :=
  (inverseUnique (invL a)).symm

/-!
Theorem. A nonempty subset closed under {lit}`a * b⁻¹` is a subgroup.

Proof. Pair the witness with itself to obtain the identity. Pair the
identity with any member to obtain its inverse. Finally pair the first
factor with the inverse of the second, and simplify the double inverse.
-/

theorem subgroupTest (S : G → Prop) (ne : ∃ a, S a)
    (step : ∀ a b, S a → S b → S (a * b⁻¹)) : Subgroup S := by
  obtain ⟨x, hx⟩ := ne
  have e := step x x hx hx
  rw [invR] at e
  have i : ∀ a, S a → S a⁻¹ := by
    intro a ha
    have h := step 1 a e ha
    rwa [unitL] at h
  refine ⟨e, ?_, fun {a} => i a⟩
  intro a b ha hb
  have h := step a b⁻¹ ha (i b hb)
  rwa [inverseTwice] at h

/-!
Exercise. Prove that the intersection of two subgroups is a subgroup.

Hint. Membership in the intersection is a pair of proofs.

Solution. Both contain the identity. To test {lit}`a * b⁻¹` for two common
members, apply inverse closure and then product closure in each subgroup
separately. The two results are exactly membership in the intersection.
-/

theorem intersection {S T : G → Prop} (s : Subgroup S) (t : Subgroup T) :
    Subgroup (fun a => S a ∧ T a) := by
  apply subgroupTest _ ⟨1, s.unit, t.unit⟩
  intro a b ha hb
  exact ⟨s.prod ha.1 (s.inverse hb.1), t.prod ha.2 (t.inverse hb.2)⟩

/-!
Example. The empty subset satisfies the pairwise closure condition but
is never a subgroup.

Proof. A pair of members would provide a proof of falsehood, from
which any conclusion follows. The identity condition fails because
membership in the empty subset is false even at the identity.
-/

theorem emptyTest :
    (∀ a b : G, False → False → (fun _ : G => False) (a * b⁻¹)) ∧
      ¬ Subgroup (fun _ : G => False) :=
  ⟨fun _ _ h _ => h, fun h => h.unit⟩

/-!
Exercise. Does the subgroup test also give a necessary condition?

Hint. Apply both closure laws to the second input first.

Solution. The identity witnesses nonemptiness. Invert b inside the
subgroup, then multiply by a on the left. This proves closure under
the operation in the test and completes the converse.
-/

theorem testConverse {S : G → Prop} (h : Subgroup S) :
    (∃ x, S x) ∧ ∀ a b, S a → S b → S (a * b⁻¹) :=
  ⟨⟨1, h.unit⟩, fun _ _ ha hb => h.prod ha (h.inverse hb)⟩

/-!
## 4. Homomorphisms and kernels

[Page 9](books/AbstractAlgebra.pdf#page=9)

A group homomorphism sends a product to the product of the images.
Its kernel consists of all inputs sent to the identity.

Scope. Preserving multiplication is the sole assumption on the map.
-/

structure Hom (G H : Type) [Group G] [Group H] where
  map : G → H
  prod : ∀ a b, map (a * b) = map a * map b

variable (f : Hom G H)

/-!
Lemma. A homomorphism sends the identity to the identity.

Proof. Write e for the identity of G. Then f(e)f(e) = f(ee) = f(e).
Thus f(e) is idempotent in H. By the idempotent criterion of Lesson 1,
it must be the identity of H.
-/

theorem mapUnit : f.map 1 = 1 := by
  apply (idempotent _).mp
  rw [← f.prod, unitL]

/-!
Theorem. Homomorphisms preserve inverses.

Proof. The product of the image and the image of the inverse is the image
of the identity. This is the target identity, so inverse uniqueness applies.
-/

theorem mapInverse (x : G) : f.map x⁻¹ = (f.map x)⁻¹ := by
  apply inverseUnique
  rw [← f.prod, invR, mapUnit]

/-!
Exercise. Prove that the kernel of a homomorphism is a subgroup.

Hint. Use the subgroup test with the identity as witness.

Solution. The identity belongs by the lemma. For two kernel elements the
image of their quotient is the product of the first image and the inverse
of the second image. Both images coincide with the identity, so this
product equals the identity.
-/

theorem kernel : Subgroup (fun a => f.map a = 1) := by
  apply subgroupTest (fun a => f.map a = 1) ⟨1, mapUnit f⟩
  intro a b ha hb
  change f.map (a * b⁻¹) = 1
  change f.map a = 1 at ha
  change f.map b = 1 at hb
  rw [f.prod, mapInverse, ha, hb, invR]

/-!
A subgroup is normal if conjugating any member k by any group element
g gives another member. This condition makes it possible to move a
kernel factor past an arbitrary factor without losing membership.

Theorem. The kernel is normal.

Proof. The image of {lit}`g * k * g⁻¹` is the product of the image of
g, the identity and the inverse factor {lit}`(f g)⁻¹`. Removing
the identity leaves two inverse factors.
-/

theorem kernelNormal (g k : G) (h : f.map k = 1) :
    f.map (g * k * g⁻¹) = 1 := by
  rw [f.prod, f.prod, mapInverse, h, unitR, invR]

/-!
Example. Wire two switches in series and record only the net effect.
Which pairs of moves produce no change?

Proof. Changing both switches twice cancels both changes. More
precisely, the net effect is the identity exactly when the two moves
are equal. One move must be the inverse of the other, and each switch
is its own inverse.
-/

theorem darkCircuit (a b : Switch) : a * b = 1 ↔ b = a := by
  constructor
  · exact fun h => inverseUnique h
  · intro h
    rw [h, flipTwice]

/-!
For the cover example, think of a twelve-hour clock and a three-hour
clock. Use addition of hours on each clock, reading the group product
as addition and the identity as zero. Reduction sends hour x to its
remainder upon division by three. We use representatives from 0 to 11.

Example. Reduction respects the addition of hours. The hours sent to
zero are precisely 0, 3, 6 and 9.

Proof. Wrapping round the first clock subtracts a multiple of twelve.
This changes the hour by a multiple of three. Reducing the two summands
first also subtracts only multiples of three. For the kernel, the four
listed multiples exhaust the multiples of three in the chosen range.
-/

def smallDial (x : Nat) := x % 3

theorem clockReduction (x y : Nat) (hx : x < 12) :
    smallDial ((x + y) % 12) = (smallDial x + smallDial y) % 3 ∧
    (smallDial x = 0 ↔ x = 0 ∨ x = 3 ∨ x = 6 ∨ x = 9) := by
  unfold smallDial
  omega

/-!
Exercise. Why does adding a kernel element on either side leave the
observed value unchanged?

Hint. Replace the image of the kernel element by the identity of H.

Solution. The product law puts the identity on the same side as the
chosen factor. Apply the corresponding unit law. There is no need to
move the two inputs past each other in G.
-/

theorem invisibleFactor (a k : G) (hk : f.map k = 1) :
    f.map (k * a) = f.map a ∧ f.map (a * k) = f.map a := by
  rw [f.prod, f.prod, hk, unitL, unitR]
  exact ⟨rfl, rfl⟩

/-!
## 5. Fibres and cosets

[Page 11](books/AbstractAlgebra.pdf#page=11)

A fibre is the set of inputs with a fixed image. For a subgroup K the
left coset {lit}`aK` consists of products {lit}`a * k` with k in K.

Scope. A fibre outside the image is empty. A coset always contains its representative.

Theorem. Two elements have equal images precisely when the inverse of
the first times the second lies in the kernel.

Proof. Expand the image of the product. If the images agree, the left
inverse law finishes. Conversely multiply the kernel equation on the left
by the first image and cancel its inverse.
-/

theorem fibre (a b : G) : f.map a = f.map b ↔ f.map (a⁻¹ * b) = 1 := by
  rw [f.prod, mapInverse]
  constructor
  · intro h
    rw [h, invL]
  · intro h
    have eq := congrArg (fun z => f.map a * z) h
    change f.map a * ((f.map a)⁻¹ * f.map b) = f.map a * 1 at eq
    rw [← assoc, invR, unitL, unitR] at eq
    exact eq.symm

/-!
Theorem. The fibre through {lit}`a` is the left coset of the kernel at {lit}`a`.

Proof. For an element {lit}`b` of the fibre choose {lit}`a⁻¹ * b` in the kernel.
Multiplication by {lit}`a` recovers {lit}`b`. Conversely multiplying by a kernel
element leaves the image unchanged.
-/

theorem coset (a b : G) :
    f.map a = f.map b ↔ ∃ k, f.map k = 1 ∧ a * k = b := by
  constructor
  · intro h
    exact ⟨a⁻¹ * b, (fibre f a b).mp h, by rw [← assoc, invR, unitL]⟩
  · rintro ⟨k, hk, rfl⟩
    rw [f.prod, hk, unitR]

/-!
Workshop. Show that a homomorphism is injective exactly when every
kernel element is the identity.

Hint. Compare a kernel element with the identity for one direction,
then compare arbitrary elements using the coset description.

Solution. Injectivity forces equality with the identity because their
images agree. Conversely two elements of the same fibre differ by
multiplication by a kernel element. With trivial kernel this changes nothing.
-/

theorem injectivity :
    (∀ a b, f.map a = f.map b → a = b) ↔ (∀ k, f.map k = 1 → k = 1) := by
  constructor
  · exact fun h k hk => h k 1 (hk.trans (mapUnit f).symm)
  · intro h a b hab
    obtain ⟨k, hk, e⟩ := (coset f a b).mp hab
    rwa [h k hk, unitR] at e

/-!
Exercise. Show that any two left cosets of the kernel are disjoint or
equal. Use the fibre through a point as the description of its coset.

Hint. Take a single common element and compare its two images.

Solution. If c lies in both fibres, then the image of a equals that of
c and hence that of b. For an arbitrary x, the two membership tests now
give the same answer. In the absence of a common c the fibres are disjoint
by definition.
-/

theorem commonFibre (a b c : G) (ha : f.map a = f.map c)
    (hb : f.map b = f.map c) (x : G) :
    (f.map a = f.map x ↔ f.map b = f.map x) := by
  rw [ha, hb]

/-!
Example. Read the highlighted fibre on the cover backwards.

Proof. An hour maps to one just when it is one more than a multiple
of three. Within a twelve-hour cycle the possibilities are 1, 4, 7
and 10. For instance, 7 and 1 differ by the kernel element 6.
-/

theorem highlightedFibre (x : Nat) (hx : x < 12) :
    smallDial x = 1 ↔ x = 1 ∨ x = 4 ∨ x = 7 ∨ x = 10 := by
  unfold smallDial
  omega

/-!
## 6. Descending to a quotient

[Page 13](books/AbstractAlgebra.pdf#page=13)

Declare two inputs equivalent when their images agree. Equality in the
target is reflexive, symmetric and transitive, so these rules hold for
the relation on inputs as well. A class consists of all inputs equivalent
to one chosen input. We write {lit}`[a]` for the class of a. The quotient is
the set of such classes.
A function defined by choosing a representative must give the same output
for equivalent representatives. In Lean, {lit}`Quot.lift` enforces this rule
and {lit}`Quot.sound` turns a related pair into equal classes.

Scope. Classes are cosets of the kernel. The quotient group maps bijectively
onto the image, which can be a proper subgroup of the target.
-/

def Classes := Quot (fun a b => f.map a = f.map b)

def project (a : G) : Classes f := Quot.mk _ a

def descend : Classes f → H :=
  Quot.lift f.map (fun _ _ h => h)

/-!
Lemma. Evaluating the descended map on the class of an input returns
its original image.

Proof. The rule defining the lift evaluates directly on a representative.
-/

theorem evaluation (a : G) : descend f (project f a) = f.map a := rfl

/-!
Theorem. The descended map is injective.

Proof. Represent the classes by two elements. Equality of the outputs
is equality of the original images. This is precisely the relation defining
the quotient and therefore identifies the classes.
-/

theorem faithful (x y : Classes f) (h : descend f x = descend f y) :
    x = y := by
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b => exact Quot.sound h

/-!
Exercise. Prove that a target element has a unique class mapping to it
exactly when it belongs to the original image.

Hint. To construct the class, start from any preimage.

Solution. A class mapping to the target has a representative whose image
is the target by evaluation. In reverse, take the class of a given preimage.
Every other class with this output equals it by injectivity.
-/

theorem uniqueClass (y : H) :
    (∃ x, descend f x = y ∧ ∀ z, descend f z = y → z = x) ↔
      (∃ a, f.map a = y) := by
  constructor
  · rintro ⟨x, hx, _⟩
    induction x using Quot.ind with
    | mk a => exact ⟨a, hx⟩
  · rintro ⟨a, ha⟩
    exact ⟨project f a, ha, fun z hz => faithful f z _ (hz.trans ha.symm)⟩

/-!
How can one multiply two classes without knowing which representatives
the reader will pick? Start by fixing the left input. Replace the right
input by another with the same image. The product still has the same
image because the map preserves products. Now perform the same test on
the left. Each test justifies one lift. Inversion needs only one test.

Definition. The identity class contains the identity of G. Multiply
representatives to multiply classes and invert a representative to
invert its class. The next three formulas let us check the group laws
by applying the injective map back to H.
-/

def classMul : Classes f → Classes f → Classes f :=
  Quot.lift (fun a =>
    Quot.lift (fun b => project f (a * b))
      (by
        intro b c h
        apply Quot.sound
        change f.map b = f.map c at h
        change f.map (a * b) = f.map (a * c)
        rw [f.prod, f.prod, h]))
    (by
      intro a c h
      funext y
      induction y using Quot.ind with
      | mk b =>
        apply Quot.sound
        change f.map a = f.map c at h
        change f.map (a * b) = f.map (c * b)
        rw [f.prod, f.prod, h])

def classInv : Classes f → Classes f :=
  Quot.lift (fun a => project f a⁻¹) (by
    intro a b h
    apply Quot.sound
    change f.map a = f.map b at h
    change f.map a⁻¹ = f.map b⁻¹
    rw [mapInverse, mapInverse, h])

/-!
Lemma. The descended map takes the identity class to the identity.

Proof. Evaluate at the representative one and use preservation of the
identity from Lesson 4.
-/

theorem descendOne : descend f (project f 1) = 1 := mapUnit f

/-!
Lemma. The image of a class product is the product of the two images.

Proof. Choose representatives a and b. Both lifts evaluate on those
representatives, reducing the claim to the homomorphism law.
-/

theorem descendMul (x y : Classes f) :
    descend f (classMul f x y) = descend f x * descend f y := by
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b => exact f.prod a b

/-!
Lemma. Descending after class inversion inverts the descended value.

Proof. For a representative a this says exactly that the image of the
inverse is the inverse of the image, proved in Lesson 4.
-/

theorem descendInv (x : Classes f) :
    descend f (classInv f x) = (descend f x)⁻¹ := by
  induction x using Quot.ind with
  | mk a => exact mapInverse f a

/-!
To see associativity, send the two bracketings into H. By the product
formula these are the two bracketings of the same three images. They
agree in H and injectivity reflects that equality back to the classes.
In the same way the identity formula gives both unit laws and the
inverse formula gives both inverse laws. This builds the quotient group.
-/

instance quotientGroup : Group (Classes f) where
  mul := classMul f
  one := project f 1
  inv := classInv f
  assoc x y z := by
    change classMul f (classMul f x y) z = classMul f x (classMul f y z)
    apply faithful f
    simp only [descendMul, assoc]
  unitL x := by
    change classMul f (project f 1) x = x
    apply faithful f
    rw [descendMul, descendOne, unitL]
  unitR x := by
    change classMul f x (project f 1) = x
    apply faithful f
    rw [descendMul, descendOne, unitR]
  invL x := by
    change classMul f (classInv f x) x = project f 1
    apply faithful f
    rw [descendMul, descendInv, invL, descendOne]
  invR x := by
    change classMul f x (classInv f x) = project f 1
    apply faithful f
    rw [descendMul, descendInv, invR, descendOne]

/-!
Lemma. The original image is a subgroup of H.

Proof. The identity has the identity as a preimage. Given preimages
a and b, their product maps to the product of their images. Inverting
a preimage supplies a preimage for the inverse. These three witnesses
give all the subgroup laws.
-/

theorem imageSubgroup : Subgroup (fun y => ∃ a, f.map a = y) := by
  refine ⟨⟨1, mapUnit f⟩, ?_, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, f.prod a b⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, mapInverse f a⟩

/-!
Theorem. The quotient by the kernel is isomorphic to the image. In
explicit terms, the descended map preserves products, is injective and
has exactly the original range.

Proof. Lesson 5 identifies the classes with cosets of the kernel. The
product formula and injectivity have already been proved. A value from
a class has an original preimage by choosing a representative. In the
opposite direction, project any original preimage. Thus restricting the
codomain to the image gives a bijective homomorphism.
-/

theorem firstIsomorphism :
    (∀ x y : Classes f, descend f (x * y) = descend f x * descend f y) ∧
    (∀ x y, descend f x = descend f y → x = y) ∧
    (∀ y, (∃ x, descend f x = y) ↔ ∃ a, f.map a = y) := by
  refine ⟨descendMul f, faithful f, fun y => ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    exact (uniqueClass f y).mp
      ⟨x, hx, fun z hz => faithful f z x (hz.trans hx.symm)⟩
  · rintro ⟨a, ha⟩
    exact ⟨project f a, ha⟩

/-!
Workshop. Predict whether the product of two classes can change if
both representatives change at once.

Hint. Compare the images of the two candidate products.

Solution. The two left images agree and the two right images agree.
Multiplying these equalities in order gives equal product images.
The quotient identifies exactly such inputs.
-/

theorem changeBoth (a b c d : G) (h : f.map a = f.map c)
    (k : f.map b = f.map d) : project f (a * b) = project f (c * d) := by
  apply faithful f
  rw [evaluation, evaluation, f.prod, f.prod, h, k]

/-!
## 7. Actions and stabilizers

[Page 17](books/AbstractAlgebra.pdf#page=17)

A left action lets each group element move points of a set. The identity
fixes every point and a product acts by applying the right factor first.
The stabilizer of a point consists of all elements fixing it.

Scope. We allow arbitrary sets of points and arbitrary actions.
-/

structure Action (G X : Type) [Group G] where
  move : G → X → X
  unit : ∀ x, move 1 x = x
  prod : ∀ a b x, move (a * b) x = move a (move b x)

variable {X : Type} (A : Action G X)

/-!
Lemma. Acting by an inverse undoes the original action.

Proof. Combine the two moves into one action of a product. The inverse
law reduces the acting element to the identity, which fixes the point.
-/

theorem undoMove (a : G) (x : X) : A.move a⁻¹ (A.move a x) = x := by
  rw [← A.prod, invL, A.unit]

/-!
Theorem. Each stabilizer is a subgroup.

Proof. The identity fixes the chosen point. A product of two elements
fixing it still fixes it, by the composition law. If a move fixes the
point, undoing the move fixes the point as well.
-/

theorem stabilizer (x : X) : Subgroup (fun a => A.move a x = x) := by
  refine ⟨A.unit x, ?_, ?_⟩
  · intro a b ha hb
    change A.move a x = x at ha
    change A.move b x = x at hb
    change A.move (a * b) x = x
    rw [A.prod, hb, ha]
  · intro a ha
    change A.move a x = x at ha
    have h := undoMove A a x
    rwa [ha] at h

/-!
Workshop. Given a move carrying x to y, express the condition that b
fixes y as a stabilizer test at x.

Hint. Follow the path from x to y, apply b, then retrace the first move.

Solution. If b fixes y, this round trip returns to x. Conversely act by
the first move on the round trip equation. Its product with its inverse
cancels, leaving the equation that b fixes y.
-/

theorem transport (a b : G) (x : X) :
    A.move b (A.move a x) = A.move a x ↔ A.move (a⁻¹ * (b * a)) x = x := by
  rw [A.prod, A.prod]
  constructor
  · intro h
    rw [h, undoMove]
  · intro h
    have e := congrArg (A.move a) h
    rwa [← A.prod, invR, A.unit] at e

/-!
The orbit of x consists of all points obtainable by moving x. Two
elements can lead to the same point. The stabilizer measures precisely
this ambiguity.

Theorem. The moves a and b agree at x exactly when b belongs to the
left coset of the stabilizer represented by a.

Proof. If their destinations agree, first perform b and then undo a.
This fixes x, and multiplying this round trip on the left by a gives b.
Conversely a stabilizing move followed by a has the same effect as a.
-/

theorem orbitFibre (x : X) (a b : G) :
    A.move a x = A.move b x ↔ ∃ k, A.move k x = x ∧ a * k = b := by
  constructor
  · intro h
    refine ⟨a⁻¹ * b, ?_, ?_⟩
    · rw [A.prod, ← h, undoMove]
    · rw [← assoc, invR, unitL]
  · rintro ⟨k, hk, rfl⟩
    rw [A.prod, hk]

/-!
Exercise. Follow the transport calculation at three positions. Move
from 1 to 2 with the left swap, exchange the two outer positions and
return by the left swap. What is the resulting permutation?

Hint. Compute the destination of 2 before deciding whether the
composite is the identity.

Solution. The first position goes to 2, stays there and returns to 1.
The second goes to 1 and then 3, where it stays. The third stays put,
then goes to 1 and finally 2. Thus the composite is the right swap.
-/

def outerSwap : Place → Place
  | first => third
  | second => second
  | third => first

theorem transportedSwap (x : Place) :
    leftSwap (outerSwap (leftSwap x)) = rightSwap x := by
  cases x <;> rfl

/-!
## 8. Integer ideals

[Page 19](books/AbstractAlgebra.pdf#page=19)

We now have two operations to consider. Addition makes the integers
a group. Multiplication lets us scale a difference by any integer.
An ideal of the integers contains zero, is closed under differences and
absorbs multiplication by any integer. The principal ideal generated by d
is written dℤ and consists of all multiples of d. Membership is witnessed by an integer factor.

Scope. We work in the ring of integers and allow the zero ideal.
-/

structure Ideal (I : Int → Prop) : Prop where
  zero : I 0
  diff : ∀ {a b}, I a → I b → I (a - b)
  absorb : ∀ r {a}, I a → I (r * a)

def multiples (d x : Int) : Prop := ∃ k, x = d * k

/-!
Example. Multiples of any fixed integer form an ideal.

Proof. Zero has factor zero. The difference of multiples has factor
the difference of the factors. Multiplying by r changes a factor k
to the factor {lit}`r * k`. Each equality follows by distributivity
and commutativity of integer multiplication.
-/

theorem principal (d : Int) : Ideal (multiples d) := by
  constructor
  · exact ⟨0, by grind⟩
  · rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k - l, by grind⟩
  · rintro r _ ⟨k, rfl⟩
    exact ⟨r * k, by grind⟩

/-!
Theorem. The ideal of multiples of d is contained in the ideal of multiples
of e precisely when d is a multiple of e.

Proof. Apply the inclusion to d itself, with factor one. Conversely, if
{lit}`d = e * k`, then any multiple of d with factor l is a multiple of e
with factor {lit}`k * l`.
-/

theorem containment (d e : Int) :
    (∀ x, multiples d x → multiples e x) ↔ multiples e d := by
  constructor
  · exact fun h => h d ⟨1, by grind⟩
  · rintro ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨k * l, by grind⟩

/-!
Exercise. Show that an ideal containing two elements a and b contains
every linear combination of them with integer coefficients.

Hint. Turn addition into subtraction of a negative multiple.

Solution. The ideal absorbs the coefficients r and negative s. Subtract
the second product from the first to obtain the desired sum.
-/

theorem combination {I : Int → Prop} (h : Ideal I) {a b : Int}
    (ha : I a) (hb : I b) (r s : Int) : I (r * a + s * b) := by
  have e : r * a + s * b = r * a - (-s) * b := by grind
  rw [e]
  exact h.diff (h.absorb r ha) (h.absorb (-s) hb)

/-!
Example. The inclusion of the multiples of 6 in the multiples of 3
is strict. A larger positive generator can give a smaller ideal.

Proof. The factorization 6 = 3 · 2 gives the inclusion by the theorem.
The integer 3 belongs to its own ideal but cannot equal 6 times an integer.
-/

theorem strictSix :
    (∀ x, multiples 6 x → multiples 3 x) ∧ ¬ multiples 6 3 := by
  refine ⟨(containment 6 3).mpr ⟨2, rfl⟩, ?_⟩
  rintro ⟨k, hk⟩
  omega

/-!
Exercise. Identify the two extreme principal ideals.

Hint. Try the given integer as the factor for the generator one.

Solution. A product with zero is zero, and conversely zero is zero
times zero. Every x is one times x. Hence the ideals generated by zero
and one are respectively the singleton zero and all integers.
-/

theorem extremeIdeals (x : Int) :
    (multiples 0 x ↔ x = 0) ∧ multiples 1 x := by
  refine ⟨⟨?_, ?_⟩, ⟨x, by grind⟩⟩
  · rintro ⟨k, e⟩
    simpa using e
  · intro h
    exact ⟨0, h⟩

/-!
How far does the list of principal ideals take us? Suppose I contains
a positive integer. Start from any such member and replace it by a
smaller positive member whenever possible. A strictly decreasing chain
of natural numbers must stop. The following lemma makes this argument
precise without assuming a procedure for testing membership.

Lemma. A predicate on natural numbers with a witness has a least witness.

Proof. Use strong induction on the given witness n. If there is a
smaller witness k, apply the induction hypothesis to k. Otherwise n
itself works, since any witness smaller than n contradicts this case.
-/

theorem leastWitness (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ p k
    · obtain ⟨k, hk, hp⟩ := h
      exact ih k hk hp
    · refine ⟨n, hn, fun j hj => ?_⟩
      exact Nat.le_of_not_gt (fun e => h ⟨j, e, hj⟩)

/-!
Lemma. A least positive element d of an integer ideal divides every
element of that ideal.

Proof. Divide x by d with remainder r between zero and d, excluding d.
The product of d with the quotient belongs to the ideal by absorption,
so its difference from x belongs as well. This difference is r.
A positive r would contradict minimality. Thus r is zero and the
division identity gives the required factor.
-/

theorem leastDivides {I : Int → Prop} (h : Ideal I) (d : Int)
    (hd : 0 < d) (hi : I d) (least : ∀ t, 0 < t → I t → d ≤ t)
    (x : Int) (hx : I x) : multiples d x := by
  have e := Int.emod_add_mul_ediv x d
  have lo := Int.emod_nonneg x (show d ≠ 0 by omega)
  have up := Int.emod_lt_of_pos x hd
  have hk := h.absorb (x / d) hi
  rw [Int.mul_comm] at hk
  have hr := h.diff hx hk
  rw [show x - d * (x / d) = x % d by omega] at hr
  have zero : x % d = 0 := by
    by_cases pos : 0 < x % d
    · have := least _ pos hr
      omega
    · omega
  exact ⟨x / d, by omega⟩

/-!
Theorem. Every ideal of the integers is generated by a nonnegative
integer.

Proof. If a positive member exists, choose the least one using the
natural number lemma. It divides every member by the remainder argument.
In reverse, all its multiples belong by absorption. If no positive
member exists, a negative member would give a positive one on subtraction
from zero. Only zero remains, and zero generates exactly this ideal.
-/

theorem everyIdeal {I : Int → Prop} (h : Ideal I) :
    ∃ d : Int, 0 ≤ d ∧ ∀ x, I x ↔ multiples d x := by
  by_cases pos : ∃ n : Nat, 0 < (n : Int) ∧ I n
  · obtain ⟨n, hn⟩ := pos
    obtain ⟨k, ⟨hk, hi⟩, least⟩ :=
      leastWitness (fun t : Nat => 0 < (t : Int) ∧ I t) n hn
    refine ⟨k, by omega, fun x => ⟨leastDivides h k hk hi ?_ x, ?_⟩⟩
    · intro t ht htI
      have et : (t.toNat : Int) = t := by omega
      have := least t.toNat (by rw [et]; exact ⟨ht, htI⟩)
      omega
    · rintro ⟨m, rfl⟩
      rw [Int.mul_comm]
      exact h.absorb m hi
  · have no : ∀ x : Int, I x → x ≤ 0 := by
      intro x hx
      by_cases hp : 0 < x
      · have e : (x.toNat : Int) = x := by omega
        exact False.elim (pos ⟨x.toNat, by rw [e]; exact ⟨hp, hx⟩⟩)
      · omega
    refine ⟨0, by decide, fun x => ?_⟩
    rw [(extremeIdeals x).1]
    constructor
    · intro hx
      have := no x hx
      have := no _ (h.diff h.zero hx)
      omega
    · rintro rfl
      exact h.zero

/-!
## 9. Coprimality certificates

[Page 23](books/AbstractAlgebra.pdf#page=23)

We call integers a and b coprime when some integer combination equals
one. The pair of coefficients is a certificate that anyone can check
using arithmetic.

Scope. We derive consequences of an explicit certificate. Computing it
by the extended Euclidean algorithm is a separate task.
-/

def Coprime (a b : Int) : Prop := ∃ u v, u * a + v * b = 1

/-!
Example. Consecutive integers are coprime.

Proof. Subtract the first integer from its successor. The coefficients
negative one and one give the required certificate.
-/

theorem consecutive (a : Int) : Coprime a (a + 1) :=
  ⟨-1, 1, by grind⟩

/-!
Theorem. If a and b are coprime and a divides the product of b and c,
then a divides c.

Proof. Multiply the certificate by c. The first term contains a already.
In the second substitute {lit}`b * c = a * k`. Factoring a from the sum
exhibits the quotient {lit}`u * c + v * k`.
-/

theorem removeCoprime {a b c : Int} (h : Coprime a b)
    (divides : multiples a (b * c)) : multiples a c := by
  obtain ⟨u, v, e⟩ := h
  obtain ⟨k, hk⟩ := divides
  refine ⟨u * c + v * k, ?_⟩
  calc
    c = (u * a + v * b) * c := by rw [e, Int.one_mul]
    _ = a * (u * c) + v * (b * c) := by grind
    _ = a * (u * c + v * k) := by rw [hk]; grind

/-!
Workshop. Find an integer congruent to r modulo a and to s modulo b
whenever a and b are coprime. A congruence means that the modulus
divides the difference, including when the modulus is zero.

Hint. The term containing b in the certificate is one modulo a.

Solution. Use {lit}`r * (v * b) + s * (u * a)`. Subtracting r leaves
{lit}`(s - r) * (u * a)` by the certificate. Subtracting s instead leaves
{lit}`(r - s) * (v * b)`. These two factorizations give the required
congruences.
-/

theorem simultaneous {a b : Int} (h : Coprime a b) (r s : Int) :
    ∃ x, multiples a (x - r) ∧ multiples b (x - s) := by
  obtain ⟨u, v, e⟩ := h
  refine ⟨r * (v * b) + s * (u * a), ⟨(s - r) * u, ?_⟩,
    ⟨(r - s) * v, ?_⟩⟩
  · have eq : v * b = 1 - u * a := by omega
    rw [eq]
    grind
  · have eq : u * a = 1 - v * b := by omega
    rw [eq]
    grind

/-!
Example. Find a number congruent to 2 modulo 3 and to 4 modulo 5.

Proof. The certificate 2 · 3 − 5 = 1 gives the trial number
2 · (−5) + 4 · 6 = 14. The differences are 12 and 10. Their
respective quotients by the moduli are 4 and 2.
-/

theorem residueFourteen :
    Coprime 3 5 ∧ multiples 3 (14 - 2) ∧ multiples 5 (14 - 4) :=
  ⟨⟨2, -1, rfl⟩, ⟨4, rfl⟩, ⟨2, rfl⟩⟩

/-!
Theorem. For coprime a and b, two solutions of the same pair of
congruences differ by a multiple of their product.

Proof. Subtract the equations for the first residue. The difference
is a times the difference of the two quotients. The second residue
gives another expression, b times some integer k. Thus a divides bk.
Remove the coprime factor b to write k as a times an integer. Substitute
to obtain a multiple of ab. This never requires division by a modulus,
so it includes modulus zero, where congruence means equality.
-/

theorem simultaneousUnique {a b x y r s : Int} (h : Coprime a b)
    (hx : multiples a (x - r)) (kx : multiples b (x - s))
    (hy : multiples a (y - r)) (ky : multiples b (y - s)) :
    multiples (a * b) (x - y) := by
  have ha := (principal a).diff hx hy
  have hb := (principal b).diff kx ky
  rw [show x - r - (y - r) = x - y by omega] at ha
  rw [show x - s - (y - s) = x - y by omega] at hb
  obtain ⟨k, e⟩ := hb
  rw [e] at ha ⊢
  obtain ⟨t, ht⟩ := removeCoprime h ha
  exact ⟨t, by rw [ht]; grind⟩

/-!
Exercise. Can we remove coprimality from the uniqueness theorem?

Hint. Use the same modulus twice.

Solution. The numbers 0 and 2 are zero modulo 2. Their difference
is a multiple of 2 but fails to be a multiple of 4. Repeating the
same test adds no information.
-/

theorem repeatedModulus : multiples 2 (2 - 0) ∧ ¬ multiples (2 * 2) (2 - 0) := by
  refine ⟨⟨1, rfl⟩, ?_⟩
  rintro ⟨k, h⟩
  omega

/-!
## 10. Polynomial evaluation

[Page 26](books/AbstractAlgebra.pdf#page=26)

List integer coefficients from constant term upward. Evaluate an empty
list as zero, and evaluate a nonempty list by adding its head to the
argument times the value of its tail. This recursive rule is Horner's method.

Scope. Trailing zero coefficients are allowed. We compare values, so no
choice of a canonical list is necessary.
-/

def evaluate : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evaluate cs x

/-!
Example. The polynomial with coefficients 6, negative 5 and 1 vanishes
at 2 and 3.

Proof. At 2, the inner expression is negative 3. At 3 it is negative 2.
In each case the final product is negative 6 and cancels the constant.
-/

theorem twoRoots : evaluate [6, -5, 1] 2 = 0 ∧ evaluate [6, -5, 1] 3 = 0 := by
  decide

/-!
Theorem. The difference of two integer arguments divides the difference
of their polynomial values.

Proof. Induct on the list. For the zero polynomial the factor is zero.
In the next step the constant terms cancel. Insert and subtract x times the tail value at y.
This writes the remaining difference as x times the difference of the tail values plus the argument difference
times the tail value at y. Substitute the inductive factor k and collect
the common argument difference.
-/

theorem differenceFactor (p : List Int) (x y : Int) :
    multiples (x - y) (evaluate p x - evaluate p y) := by
  induction p with
  | nil => exact ⟨0, by simp [evaluate]⟩
  | cons c p ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨x * k + evaluate p y, ?_⟩
    simp only [evaluate]
    calc
      _ = x * (evaluate p x - evaluate p y) + (x - y) * evaluate p y := by grind
      _ = _ := by rw [hk]; grind

/-!
Exercise. Show that every integer root divides the constant term.

Hint. Compare the values at the root and zero.

Solution. The value at zero is the constant and the value at the root
is zero. Their difference in that order is divisible by the negative
of the root. Negating the factor yields a multiple of the root itself.
-/

theorem rootTest (c : Int) (p : List Int) (r : Int)
    (h : evaluate (c :: p) r = 0) : multiples r c := by
  obtain ⟨k, hk⟩ := differenceFactor (c :: p) 0 r
  rw [h] at hk
  simp [evaluate] at hk
  exact ⟨-k, by grind⟩

/-!
Example. Factor the polynomial of the opening calculation for every
integer input, including inputs other than the two roots.

Proof. Horner's rule gives 6 + x(−5 + x). Distribute and split
the coefficient −5 into −2 and −3. The four terms group into
the product of x − 2 with x − 3.
-/

theorem factored (x : Int) :
    evaluate [6, -5, 1] x = (x - 2) * (x - 3) := by
  simp only [evaluate]
  grind

/-!
Exercise. What does the root test say when the root is zero?

Hint. A multiple of zero can only be zero.

Solution. Apply the test, then identify the zero ideal by Lesson 8.
Conversely a zero constant term leaves a product by zero at the input zero.
-/

theorem atZero (c : Int) (p : List Int) : evaluate (c :: p) 0 = 0 ↔ c = 0 := by
  constructor
  · exact fun h => (extremeIdeals c).1.mp (rootTest c p 0 h)
  · intro h
    simp [evaluate, h]

/-!
## 11. Arithmetic in a quadratic extension

[Page 28](books/AbstractAlgebra.pdf#page=28)

Write the rational pair (a,b) for a formal expression a plus b times i,
where the square of i is negative one. Expanding products defines
multiplication. Conjugation negates the second coordinate. The norm is
the sum of the squares of the two coordinates.

Scope. Only rational coordinates are used. We check the formulas directly,
without assuming field operations for pairs.
-/

abbrev Pair := Rat × Rat

def times (z w : Pair) : Pair :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def conjugate (z : Pair) : Pair := (z.1, -z.2)

def norm (z : Pair) : Rat := z.1 * z.1 + z.2 * z.2

/-!
Lemma. Multiplication by the conjugate returns the norm in the first
coordinate and zero in the second.

Proof. The first coordinate subtracts the negative of a square. The
second is a sum of two opposite products because scalars commute.
-/

theorem conjugateProduct (z : Pair) : times z (conjugate z) = (norm z, 0) := by
  apply Prod.ext <;> simp only [times, conjugate, norm] <;> grind

/-!
Theorem. The norm is multiplicative.

Proof. Square both coordinates of the product. The two mixed terms have
opposite signs and cancel. Group the remaining four terms by the two
squared coordinates of the first factor to obtain a product of norms.
-/

theorem normProduct (z w : Pair) : norm (times z w) = norm z * norm w := by
  unfold norm times
  dsimp
  grind

/-!
Workshop. Given a pair of nonzero norm, construct a right inverse.

Hint. Scale the conjugate by the reciprocal of the norm.

Solution. Use coordinates {lit}`(a / n, -b / n)`, where n is the norm.
In the second coordinate the two cross products still cancel. The first
is n times its reciprocal, which equals one by the hypothesis.
-/

theorem rightInverse (z : Pair) (h : norm z ≠ 0) :
    ∃ w, times z w = (1, 0) := by
  refine ⟨(z.1 / norm z, -z.2 / norm z), ?_⟩
  apply Prod.ext <;> simp only [times, Rat.div_def]
  · have e := Rat.mul_inv_cancel _ h
    unfold norm at *
    grind
  · grind

/-!
Lemma. Every rational square is nonnegative.

Proof. For a nonnegative input, multiply two nonnegative numbers.
For a nonpositive input, negate both factors. Their signs cancel and
the two new factors are nonnegative.
-/

theorem squareBound (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have k : 0 ≤ -x := by grind
    have e := Rat.mul_nonneg k k
    rwa [show -x * -x = x * x by grind] at e

/-!
Theorem. The norm is zero exactly at the zero pair.

Proof. Each square is nonnegative. If either were positive the sum
would be positive, so each square vanishes. A rational product can
vanish only when a factor vanishes. The converse follows by substitution.
-/

theorem normZero (z : Pair) : norm z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    unfold norm at h
    have ha := squareBound z.1
    have hb := squareBound z.2
    have a := Rat.mul_eq_zero.mp (show z.1 * z.1 = 0 by grind)
    have b := Rat.mul_eq_zero.mp (show z.2 * z.2 = 0 by grind)
    exact Prod.ext (a.elim id id) (b.elim id id)
  · rintro rfl
    decide +kernel

/-!
Theorem. Every nonzero rational pair has a two-sided inverse.

Proof. The preceding theorem rules out a zero norm. The workshop
therefore gives a right inverse. The product formula is symmetric
because rational multiplication commutes and the two terms in its
second coordinate may be exchanged. The same pair is a left inverse.
-/

theorem pairInverse (z : Pair) (h : z ≠ (0, 0)) :
    ∃ w, times z w = (1, 0) ∧ times w z = (1, 0) := by
  obtain ⟨w, hw⟩ := rightInverse z (fun e => h ((normZero z).mp e))
  refine ⟨w, hw, ?_⟩
  rw [← hw]
  apply Prod.ext <;> simp only [times] <;> grind

/-!
Example. Invert the pair (1, 2).

Proof. Its norm is 1 + 4 = 5. Dividing the conjugate by five gives
(1/5, −2/5). In either order the first coordinate is 1/5 + 4/5
and the second is 2/5 − 2/5.
-/

theorem fifths : norm (1, 2) = 5 ∧
    times (1, 2) (1/5, -2/5) = (1, 0) ∧
    times (1/5, -2/5) (1, 2) = (1, 0) := by
  decide +kernel

/-!
Exercise. Could two nonzero rational pairs multiply to zero?

Hint. Apply the norm before reasoning about either coordinate.

Solution. A zero product has zero norm. Multiplicativity then gives
a zero product of rational norms. At least one norm is zero and hence
the corresponding pair is zero.
-/

theorem noZeroProducts (z w : Pair) (h : times z w = (0, 0)) :
    z = (0, 0) ∨ w = (0, 0) := by
  have e := (normZero _).mpr h
  rw [normProduct, Rat.mul_eq_zero, normZero, normZero] at e
  exact e

/-!
## 12. Fixed points and symmetry

[Page 31](books/AbstractAlgebra.pdf#page=31)

An involution is a map whose second application returns the starting
point. Its fixed points satisfy equality with their own image.

Scope. We investigate conjugation on the same rational pairs. The
resulting symmetry acts on the multiplicative structure.
-/

/-!
Lemma. Conjugation is an involution.

Proof. The first coordinate is unchanged both times. Double negation
restores the second coordinate.
-/

theorem involution (z : Pair) : conjugate (conjugate z) = z := by
  simp [conjugate]

/-!
Theorem. Conjugation preserves products.

Proof. In the first coordinate, changing both second coordinates to
their negatives preserves their product. In the second coordinate each
term changes sign exactly once. This gives the conjugated product.
-/

theorem conjugateTimes (z w : Pair) :
    conjugate (times z w) = times (conjugate z) (conjugate w) := by
  apply Prod.ext <;> simp only [conjugate, times] <;> grind

/-!
Exercise. Identify the fixed points of conjugation.

Hint. Compare the second coordinates and use the fact that the
coefficients are rational.

Solution. Equality forces the second coordinate to be its own negative.
Doubling it gives zero, so it is zero. Conversely if this coordinate
vanishes then negation leaves both coordinates unchanged.
-/

theorem fixedPoints (z : Pair) : conjugate z = z ↔ z.2 = 0 := by
  constructor
  · intro h
    have e : -z.2 = z.2 := congrArg Prod.snd h
    grind
  · intro h
    apply Prod.ext <;> simp [conjugate, h]

/-!
Example. Reflect (1, 2) across the horizontal axis. What changes and
what stays fixed?

Proof. Conjugation keeps the horizontal coordinate 1 and sends the
vertical coordinate 2 to −2. Its square is unchanged, so both points
have the same norm. The point (1, 0) halfway between them is fixed.
-/

theorem mirror : conjugate (1, 2) = (1, -2) ∧
    norm (conjugate (1, 2)) = norm (1, 2) ∧ conjugate (1, 0) = (1, 0) := by
  decide +kernel

/-!
Exercise. Prove that conjugation sends a pair and its inverse to
another pair of mutual inverses.

Hint. Conjugate the two product equations.

Solution. The product rule moves conjugation through each product,
and the identity pair is fixed because its second coordinate is zero.
-/

theorem mirrorInverse (z w : Pair) (h : times z w = (1, 0))
    (k : times w z = (1, 0)) :
    times (conjugate z) (conjugate w) = (1, 0) ∧
    times (conjugate w) (conjugate z) = (1, 0) := by
  rw [← conjugateTimes, ← conjugateTimes, h, k]
  exact ⟨mirror.2.2, mirror.2.2⟩

/-!
## 13. Splitting a linear projection

[Page 33](books/AbstractAlgebra.pdf#page=33)

Keep the same pairs but change the question. Instead of multiplying
two pairs, scale each one and add them coordinate by coordinate.
A linear map on the rational plane respects these linear combinations.
A projection is a linear map equal to its square under composition. A
point in the image is the output for some input, and a point in the
kernel is sent to zero.

Scope. All coordinates and all coefficients lie in the rational field.
The projection itself is arbitrary.
-/

def combine (a : Rat) (x : Pair) (b : Rat) (y : Pair) : Pair :=
  (a * x.1 + b * y.1, a * x.2 + b * y.2)

structure Projection where
  map : Pair → Pair
  linear : ∀ a x b y, map (combine a x b y) = combine a (map x) b (map y)
  square : ∀ x, map (map x) = map x

variable (P : Projection)

/-!
Lemma. A point belongs to the image precisely when it is fixed.

Proof. A second application leaves every output unchanged. Conversely
a fixed point supplies its own preimage.
-/

theorem imageTest (x : Pair) : (∃ y, P.map y = x) ↔ P.map x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact P.square y
  · exact fun h => ⟨x, h⟩

/-!
Theorem. Every vector is the sum of an image vector and a kernel vector.

Proof. Take the image vector to be the projection of the input. Subtract
it from that input. By linearity, projecting the difference gives the
projection minus its second projection, which vanishes. Adding back the
first vector recovers the input in each coordinate.
-/

theorem split (x : Pair) :
    ∃ u v, P.map u = u ∧ P.map v = (0, 0) ∧ combine 1 u 1 v = x := by
  refine ⟨P.map x, combine 1 x (-1) (P.map x), P.square x, ?_, ?_⟩
  · rw [P.linear, P.square]
    apply Prod.ext <;> simp only [combine] <;> grind
  · apply Prod.ext <;> simp only [combine] <;> grind

/-!
Workshop. Prove uniqueness of the decomposition by recovering both
summands from the sum.

Hint. Project the sum and then subtract the recovered component.

Solution. The first component is fixed, and the second projects to zero.
Thus the projection of the sum is its first component. In each coordinate,
subtracting this projection from the sum gives the second component.
-/

theorem recover (x u v : Pair) (hu : P.map u = u) (hv : P.map v = (0, 0))
    (h : combine 1 u 1 v = x) :
    u = P.map x ∧ v = combine 1 x (-1) (P.map x) := by
  subst x
  rw [P.linear, hu, hv]
  constructor <;> apply Prod.ext <;> simp only [combine] <;> grind

/-!
Example. Send (x, y) to (x + y, 0). Check this is a projection and
split (2, 3) into a fixed vector and a vector sent to zero.

Proof. Adding coordinates distributes over every linear combination.
The output already lies on the horizontal axis, so a second application
adds zero. For our point the projection gives (5, 0). Subtracting gives
(−3, 3), whose coordinates sum to zero. The two vectors add to (2, 3).
-/

def slant : Projection where
  map x := (x.1 + x.2, 0)
  linear := by
    intro a x b y
    apply Prod.ext <;> simp only [combine] <;> grind
  square := by intro x; simp [Rat.add_zero]

theorem slantSplit :
    slant.map (2, 3) = (5, 0) ∧ slant.map (5, 0) = (5, 0) ∧
    slant.map (-3, 3) = (0, 0) ∧ combine 1 (5, 0) 1 (-3, 3) = (2, 3) := by
  decide +kernel

/-!
Exercise. Which vectors are both in the image and in the kernel of P?

Hint. Apply the image test before using the kernel equation.

Solution. Such a vector is fixed and is sent to zero. Consequently
it is zero. Conversely linearity applied with two zero coefficients
sends the zero vector to zero, so it belongs to both sets.
-/

theorem commonVector (x : Pair) :
    ((∃ y, P.map y = x) ∧ P.map x = (0, 0)) ↔ x = (0, 0) := by
  rw [imageTest]
  constructor
  · exact fun h => h.1.symm.trans h.2
  · rintro rfl
    have e := P.linear 0 (0, 0) 0 (0, 0)
    simp [combine, Rat.zero_mul, Rat.add_zero] at e
    exact ⟨e, e⟩

/-!
## 14. Exactness from a projection

[Page 36](books/AbstractAlgebra.pdf#page=36)

Two successive maps are exact at their common space when the image of
the first equals the kernel of the second. Start from a projection P.
Its complementary map Q sends each vector to its difference from its
projection. The two maps give a sequence by using P and Q alternately.

Scope. We verify both image and kernel equalities on the rational plane.
No finite length or endpoint condition is imposed on the sequence.
-/

def remainder (x : Pair) : Pair := combine 1 x (-1) (P.map x)

/-!
Lemma. The projection of every remainder is zero.

Proof. By linearity this projection is the original projection minus
its own projection. The two terms agree by idempotence.
-/

theorem projectedRemainder (x : Pair) : P.map (remainder P x) = (0, 0) := by
  rw [remainder, P.linear, P.square]
  apply Prod.ext <;> simp only [combine] <;> grind

/-!
Theorem. The image of the remainder map equals the kernel of P.

Proof. Every remainder is in the kernel by the lemma. If a vector lies
in the kernel, subtracting its projection subtracts zero. It is therefore
its own preimage under the remainder map.
-/

theorem exactAtProjection (x : Pair) :
    (∃ y, remainder P y = x) ↔ P.map x = (0, 0) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact projectedRemainder P y
  · intro h
    refine ⟨x, ?_⟩
    rw [remainder, h]
    apply Prod.ext <;> simp only [combine] <;> grind

/-!
Exercise. Prove exactness in the other order.

Hint. Which vectors are fixed by a projection?

Solution. By the image test, membership in the image of P means that
P fixes the vector. This is equivalent to the vanishing of the difference
between the vector and its projection in each coordinate.
-/

theorem exactAtRemainder (x : Pair) :
    (∃ y, P.map y = x) ↔ remainder P x = (0, 0) := by
  rw [imageTest, remainder]
  constructor
  · intro h
    rw [h]
    apply Prod.ext <;> simp only [combine] <;> grind
  · intro h
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    simp only [combine] at e₁ e₂
    apply Prod.ext <;> grind

/-!
Example. Find the image of the complementary projection from Lesson 13.

Proof. Subtract (x + y, 0) from (x, y) to obtain (−y, y). The
coordinates sum to zero. Conversely, if they sum to zero the original
projection vanishes, and exactness supplies a preimage.
-/

theorem slantLine (x : Pair) :
    remainder slant x = (-x.2, x.2) ∧
    ((∃ y, remainder slant y = x) ↔ x.1 + x.2 = 0) := by
  constructor
  · apply Prod.ext <;> simp only [remainder, combine, slant] <;> grind
  · rw [exactAtProjection]
    simp [slant]

/-!
Workshop. Is a zero composite sufficient for exactness?

Hint. Make both maps zero. Test the vector (1, 0) in the middle space.

Solution. Every vector goes to zero twice. The kernel of the second map
contains (1, 0), while every output of the first map has first coordinate
zero. This is precisely where reverse inclusion fails.
-/

def zeroMap (_ : Pair) : Pair := (0, 0)

theorem zeroComposite :
    (∀ x, zeroMap (zeroMap x) = (0, 0)) ∧
    zeroMap (1, 0) = (0, 0) ∧ ¬ ∃ y, zeroMap y = (1, 0) := by
  refine ⟨fun _ => rfl, rfl, ?_⟩
  rintro ⟨y, h⟩
  have e : (0 : Rat) = 1 := congrArg Prod.fst h
  exact (by decide : (0 : Rat) ≠ 1) e

/-!
## 15. Crossed homomorphisms

[Page 38](books/AbstractAlgebra.pdf#page=38)

In Lesson 7 each group element moved a point. Now let the points
be rational numbers and let a move first scale and then translate.
A scalar representation assigns a rational multiplier to each group
element. Products of group elements give products of multipliers, and
the identity gets one. A crossed homomorphism assigns a translation d
so that acting first by b and then by a produces translation
{lit}`d a + χ a * d b`. This is also called a one-cocycle.

Scope. We work with actions on the rational line. The multipliers depend
on the group element but never on the point acted upon.
-/

structure ScalarRep (G : Type) [Group G] where
  value : G → Rat
  unit : value 1 = 1
  prod : ∀ a b, value (a * b) = value a * value b

variable (χ : ScalarRep G)

def Crossed (d : G → Rat) : Prop :=
  ∀ a b, d (a * b) = d a + χ.value a * d b

def affine (d : G → Rat) (a : G) (x : Rat) := χ.value a * x + d a

/-!
Lemma. A crossed homomorphism sends the identity element to zero.

Proof. Insert the identity twice into the crossed law. Its multiplier
is one, so its translation equals twice itself. Subtraction gives zero.
-/

theorem crossedUnit {d : G → Rat} (h : Crossed χ d) : d 1 = 0 := by
  have e := h 1 1
  rw [unitL, χ.unit] at e
  grind

/-!
Theorem. The affine formulas associated to a crossed homomorphism
give a group action on the rational line.

Proof. The identity has multiplier one and translation zero, so fixes
all points. For a product, distribute the outer scalar across the inner
affine expression. The coefficient is the product of multipliers and
the constant term is exactly the crossed law.
-/

theorem affineAction {d : G → Rat} (h : Crossed χ d) :
    (∀ x, affine χ d 1 x = x) ∧
    (∀ a b x, affine χ d (a * b) x = affine χ d a (affine χ d b x)) := by
  constructor
  · intro x
    rw [affine, χ.unit, crossedUnit χ h]
    grind
  · intro a b x
    unfold affine
    rw [χ.prod, h]
    grind

/-!
Workshop. Choose a centre c. Construct translations making every affine
move fix c and prove the crossed law for them.

Hint. Solve the fixed point equation for the translation.

Solution. Subtract the image of c under the linear part from c. On
composing two moves, the two middle terms cancel and leave c minus
the product multiplier times c. Substitution also verifies the fixed
point equation.
-/

theorem centred (c : Rat) :
    Crossed χ (fun a => c - χ.value a * c) ∧
    (∀ a, affine χ (fun b => c - χ.value b * c) a c = c) := by
  constructor
  · intro a b
    dsimp only
    rw [χ.prod]
    grind
  · intro a
    unfold affine
    grind

/-!
Lemma. No multiplier in a scalar representation can be zero.

Proof. The multipliers of a and its inverse multiply to the multiplier
of the identity, which is one. A zero factor would give zero instead.
-/

theorem multiplierNonzero (a : G) : χ.value a ≠ 0 := by
  intro h
  have e := χ.prod a a⁻¹
  rw [invR, χ.unit, h] at e
  grind

/-!
The two laws already proved give the data required by the definition
of an action in Lesson 7. We can now use the stabilizer test for this affine action.
-/

def affineMoves {d : G → Rat} (h : Crossed χ d) : Action G Rat where
  move := affine χ d
  unit := (affineAction χ h).1
  prod := (affineAction χ h).2

/-!
Example. Let a switch act on the rational line. Leave has multiplier
one and flip has multiplier negative one. Choose centre 3. What move
does flip produce?

Proof. Two flips have multiplier one, and leaving the switch alone
preserves the other multiplier. Thus the rule respects products.
The required translation for flip is 3 − (−1) · 3 = 6. The move
sends x to 6 − x. A second flip returns x and the point 3 is fixed.
-/

def sign : ScalarRep Switch where
  value a := if a.bit then -1 else 1
  unit := rfl
  prod := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;> decide +kernel

def reflect := affineMoves sign (centred sign 3).1

theorem flipLine (x : Rat) :
    reflect.move ⟨true⟩ x = 6 - x ∧
    reflect.move ⟨true⟩ (reflect.move ⟨true⟩ x) = x ∧
    reflect.move ⟨true⟩ 3 = 3 := by
  refine ⟨?_, ?_, (centred sign 3).2 _⟩
  · change (-1 : Rat) * x + (3 - -1 * 3) = 6 - x
    grind
  · rw [← reflect.prod, flipTwice, reflect.unit]

/-!
Exercise. Is there another point fixed by flip on the rational line?

Hint. Apply the explicit formula for the reflected point.

Solution. A fixed point satisfies 6 − x = x. Add x and divide by two
to get 3. Substitution proves the converse.
-/

theorem reflectionCentre (x : Rat) : reflect.move ⟨true⟩ x = x ↔ x = 3 := by
  rw [(flipLine x).1]
  grind

/-!
## 16. A vanishing argument

[Page 41](books/AbstractAlgebra.pdf#page=41)

A translation rule arising from a centre as in the workshop is called
a coboundary. A central element commutes with every member of the group.
We will use one central element to find a common fixed point for all
the moves. We then construct the quotient set of translation rules and
show that it has a single class under the same hypothesis.

Scope. The quotient records cohomology classes as a set. No group law on
those classes is required. The multiplier condition matters even for integer steps.
-/

/-!
Lemma. For commuting a and z, the translation of a multiplied by one
minus the multiplier of z equals the translation of z multiplied by one
minus the multiplier of a.

Proof. Expand the translation of the product in both orders. Since the
products agree, the expansions agree. Collecting the terms involving
each translation gives the formula.
-/

theorem compareTranslations {d : G → Rat} (h : Crossed χ d)
    (a z : G) (e : a * z = z * a) :
    d a * (1 - χ.value z) = d z * (1 - χ.value a) := by
  have eq := h a z
  rw [e, h z a] at eq
  grind

/-!
Theorem. If a central element has multiplier different from one, every
crossed homomorphism is a coboundary.

Proof. Take the centre to be the translation of z divided by one minus
its multiplier, so {lit}`c = d(z)/(1 − χ(z))`. This denominator is nonzero. Multiply the proposed formula
for each a by the denominator. The lemma gives equality of the products,
and cancellation recovers the formula for a.
-/

theorem vanishing (z : G) (hz : ∀ a, a * z = z * a) (hn : χ.value z ≠ 1)
    {d : G → Rat} (h : Crossed χ d) :
    ∃ c : Rat, ∀ a, d a = c - χ.value a * c := by
  have nz : 1 - χ.value z ≠ 0 := by grind
  let c := d z / (1 - χ.value z)
  have hc : c * (1 - χ.value z) = d z := Rat.div_mul_cancel nz
  refine ⟨c, ?_⟩
  intro a
  have e := compareTranslations χ h a z (hz a)
  rw [← hc] at e
  have k : (d a - (c - χ.value a * c)) * (1 - χ.value z) = 0 := by grind
  have zero := (Rat.mul_eq_zero.mp k).resolve_right nz
  grind

/-!
Exercise. Prove uniqueness of the centre when any element has multiplier
different from one.

Hint. Evaluate the two proposed formulas at that element.

Solution. Subtraction gives the difference of the centres times one
minus the multiplier equal to zero. Since the second factor is nonzero,
the centres agree. This step does not use centrality.
-/

theorem uniqueCentre (z : G) (hn : χ.value z ≠ 1) (c t : Rat)
    (h : ∀ a, c - χ.value a * c = t - χ.value a * t) : c = t := by
  have e := h z
  have k : (c - t) * (1 - χ.value z) = 0 := by grind
  rcases Rat.mul_eq_zero.mp k with u | u <;> grind

/-!
Define a cocycle to be a translation function together with its crossed
law. Identify two cocycles when their pointwise difference is a
coboundary. This relation is reflexive with centre zero, symmetric by
negating a centre and transitive by adding centres. Its classes form
the first cohomology set for the given action.
-/

def Cocycles := { d : G → Rat // Crossed χ d }

def cohomologous (u v : Cocycles χ) : Prop :=
  ∃ c : Rat, ∀ a, u.val a - v.val a = c - χ.value a * c

def HOne := Quot (cohomologous χ)

/-!
Lemma. Being cohomologous is an equivalence relation.

Proof. For a cocycle paired with itself every difference vanishes.
Reversing the difference negates the centre. For a chain through v,
add the two equations. The values of v cancel and the multiplier
distributes over the sum of the two centres.
-/

theorem sameClassLaws : Equivalence (cohomologous χ) := by
  constructor
  · exact fun _ => ⟨0, fun _ => by grind⟩
  · rintro u v ⟨c, h⟩
    exact ⟨-c, fun a => by have := h a; grind⟩
  · rintro u v w ⟨c, h⟩ ⟨t, k⟩
    refine ⟨c + t, fun a => ?_⟩
    have := h a
    have := k a
    grind

/-!
Theorem. Under the central element criterion, the first cohomology
set has exactly one class.

Proof. The centre zero supplies at least one cocycle. Represent any
other class by d. The vanishing theorem gives a centre for d. The
cocycle at centre zero is identically zero, so the same centre witnesses
that d differs from it by a coboundary. The two classes agree.
-/

theorem singleClass (z : G) (hz : ∀ a, a * z = z * a) (hn : χ.value z ≠ 1) :
    ∃ x : HOne χ, ∀ y : HOne χ, y = x := by
  let base : Cocycles χ := ⟨_, (centred χ 0).1⟩
  refine ⟨Quot.mk _ base, ?_⟩
  intro y
  induction y using Quot.ind with
  | mk d =>
    obtain ⟨c, h⟩ := vanishing χ z hz hn d.property
    apply Quot.sound
    refine ⟨c, fun a => ?_⟩
    change d.val a - (0 - χ.value a * 0) = c - χ.value a * c
    rw [h]
    grind

/-!
Workshop. Why require a multiplier different from one? Consider the
integers under addition. Encode a step by its signed integer length.
Composition adds lengths, so the group identity is the step of length
zero. Take the constant multiplier one and translate by the length.

Hint. Compare the translation of a step of length one with any
coboundary at that step.

Solution. The crossed law reduces to addition of rational images of
integers. Every coboundary is identically zero for this multiplier.
The step of length one translates by one, so no centre exists.
-/

structure Step where
  size : Int

instance stepGroup : Group Step where
  mul a b := ⟨a.size + b.size⟩
  one := ⟨0⟩
  inv a := ⟨-a.size⟩
  assoc a b c := congrArg Step.mk (Int.add_assoc _ _ _)
  unitL := by rintro ⟨a⟩; exact congrArg Step.mk (Int.zero_add a)
  unitR := by rintro ⟨a⟩; exact congrArg Step.mk (Int.add_zero a)
  invL := by rintro ⟨a⟩; exact congrArg Step.mk (show -a + a = 0 by omega)
  invR := by rintro ⟨a⟩; exact congrArg Step.mk (show a + -a = 0 by omega)

def trivialScale : ScalarRep Step where
  value _ := 1
  unit := rfl
  prod _ _ := by decide +kernel

theorem movingOrigin :
    Crossed trivialScale (fun a => (a.size : Rat)) ∧
    ¬ ∃ c : Rat, ∀ a : Step, (a.size : Rat) = c - trivialScale.value a * c := by
  constructor
  · intro a b
    change ((a.size + b.size : Int) : Rat) = a.size + 1 * (b.size : Rat)
    rw [Rat.intCast_add]
    grind
  · rintro ⟨c, hc⟩
    have h := hc ⟨1⟩
    change (1 : Rat) = c - 1 * c at h
    grind

/-!
## 17. Characters of plane representations

[Page 44](books/AbstractAlgebra.pdf#page=44)

A two-dimensional representation assigns a square matrix to each group
element. The identity goes to the identity matrix and multiplication
is preserved. A matrix here lists the top row a, b and the bottom row c, d.
A matrix acts on a column by multiplying each row by that column and
adding the products. To multiply U by V, use each column of V in turn.
For example the upper left entry is {lit}`U.a * V.a + U.b * V.c`.
The trace is the sum of the two diagonal entries. The character is the
function sending a group element to the trace of its matrix.

Scope. We study representations by two-by-two rational matrices. Their
multiplication is written out using row by column products.
-/

structure Matrix where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def product (U V : Matrix) : Matrix :=
  ⟨U.a * V.a + U.b * V.c, U.a * V.b + U.b * V.d,
   U.c * V.a + U.d * V.c, U.c * V.b + U.d * V.d⟩

def trace (U : Matrix) := U.a + U.d

structure PlaneRep (G : Type) [Group G] where
  mat : G → Matrix
  unit : mat 1 = ⟨1, 0, 0, 1⟩
  prod : ∀ a b, mat (a * b) = product (mat a) (mat b)

variable (R : PlaneRep G)

def character (a : G) := trace (R.mat a)

/-!
Lemma. The trace of a product of two matrices is unchanged when the
factors are exchanged.

Proof. Expand the two diagonal entries and add. Each of the four scalar
products appears in the reverse expansion as well, with the two factors
interchanged. Scalar multiplication commutes.
-/

theorem traceSwap (U V : Matrix) : trace (product U V) = trace (product V U) := by
  simp only [trace, product]
  grind

/-!
Theorem. The character has the same value at an element and every
conjugate of that element.

Proof. Regard the conjugate as the product of the conjugating element
and the rest. Interchange these two factors inside the trace. In the new
order the conjugating element follows its inverse. Their product is
the identity, leaving the original character value.
-/

theorem classFunction (a g : G) :
    character R (g * a * g⁻¹) = character R a := by
  unfold character
  rw [assoc, R.prod, traceSwap, ← R.prod, assoc, invL, unitR]

/-!
Exercise. Show that a plane representation of the identity has character
two, and deduce that a character value different from two rules out membership
in the kernel.

Hint. The kernel consists of group elements mapped to the identity matrix.

Solution. Both diagonal entries of the identity matrix equal one. If the
matrix of a were the identity matrix, its trace would equal that same
sum. A different trace contradicts this equality.
-/

theorem kernelTest (a : G) :
    character R 1 = 2 ∧
      (character R a ≠ 2 → R.mat a ≠ ⟨1, 0, 0, 1⟩) := by
  constructor
  · rw [character, R.unit]
    decide +kernel
  · intro h e
    apply h
    rw [character, e]
    decide +kernel

/-!
Lemma. The matrix assigned to the inverse element is a two-sided
inverse of the assigned matrix.

Proof. Each matrix product is the matrix assigned to the corresponding
group product. In either order this is the group identity. Its matrix
is the identity matrix by the unit law.
-/

theorem matrixInverse (a : G) :
    product (R.mat a) (R.mat a⁻¹) = ⟨1, 0, 0, 1⟩ ∧
    product (R.mat a⁻¹) (R.mat a) = ⟨1, 0, 0, 1⟩ := by
  rw [← R.prod, ← R.prod, invR, invL, R.unit]
  exact ⟨rfl, rfl⟩

/-!
Lemma. Matrix multiplication is associative.

Proof. For the upper left entry, each bracketing sums four products.
Each product chooses a column from the first row of U and a row from
the first column of W, with the corresponding entry of V between them.
Distributing gives the same four terms. Repeating this calculation with
each choice of outer row and column gives equality of all four entries.
-/

theorem matrixAssoc (U V W : Matrix) :
    product (product U V) W = product U (product V W) := by
  simp only [product, Matrix.mk.injEq]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-!
Theorem. Changing coordinates preserves the trace. More precisely,
if TS is the identity then the trace of SMT equals the trace of M.

Proof. Regard the same linear map in two coordinate systems. T converts
an input to the old coordinates and S converts the output back.
In the trace move S from the front to the end. Reassociate to obtain
M times TS. Substituting the identity leaves the two diagonal entries
of M unchanged. Only the displayed inverse relation is needed.
-/

theorem traceCoordinates (S M T : Matrix) (h : product T S = ⟨1, 0, 0, 1⟩) :
    trace (product S (product M T)) = trace M := by
  rw [traceSwap, matrixAssoc, h]
  simp [trace, product, Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.zero_add]

/-!
Workshop. Does trace two force membership in the kernel? Represent a
step of length n by the shear with rows (1, n) and (0, 1).

Hint. Multiply shears before examining a single nonzero step.

Solution. The upper right entry of the product is the sum of the two
lengths. The other entries stay fixed, and length zero gives the identity.
This is a representation of the additive integers from Lesson 16. The
diagonal entries always sum to two. The step of length one has upper
right entry one, whereas that entry in the identity is zero.
-/

def shear : PlaneRep Step where
  mat x := ⟨1, x.size, 0, 1⟩
  unit := by rfl
  prod x y := by
    change Matrix.mk 1 ((x.size + y.size : Int) : Rat) 0 1 =
      product ⟨1, x.size, 0, 1⟩ ⟨1, y.size, 0, 1⟩
    rw [Rat.intCast_add]
    simp [product, Rat.one_mul, Rat.mul_one, Rat.mul_zero,
      Rat.zero_mul, Rat.add_zero, Rat.zero_add, Rat.add_comm]

theorem traceTwoOutsideKernel :
    (∀ a, character shear a = 2) ∧ shear.mat ⟨1⟩ ≠ ⟨1, 0, 0, 1⟩ := by
  constructor
  · intro a
    change (1 : Rat) + 1 = 2
    decide +kernel
  · intro h
    have e : (1 : Rat) = 0 := congrArg Matrix.b h
    exact (by decide : (1 : Rat) ≠ 0) e

/-!
## 18. Reading the determinant from the character

[Page 48](books/AbstractAlgebra.pdf#page=48)

The determinant of a two-by-two matrix is the product along its main
diagonal minus the product along its other diagonal. It provides a way
to recover a scalar representation from a plane representation.

Scope. The trace–determinant identity uses dimension two. We express it with a factor
of two on the left to avoid division in the proof.
-/

def det (U : Matrix) := U.a * U.d - U.b * U.c

/-!
Lemma. The determinant of a product is the product of the determinants.

Proof. Expand both diagonal products of the matrix product. The terms
using the same column of the first matrix twice cancel between the two
products. Collecting the four remaining terms gives exactly the two
determinant factors.
-/

theorem detProduct (U V : Matrix) : det (product U V) = det U * det V := by
  simp only [det, product]
  grind

/-!
Theorem. Taking determinants in a plane representation gives a scalar
representation.

Proof. The identity matrix has determinant one. For each product of
elements, first apply the representation law, then apply multiplicativity
of the determinant.
-/

theorem determinantLaw :
    det (R.mat 1) = 1 ∧
      (∀ a b, det (R.mat (a * b)) = det (R.mat a) * det (R.mat b)) := by
  constructor
  · rw [R.unit]
    decide +kernel
  · intro a b
    rw [R.prod, detProduct]

/-!
Workshop. Recover twice the determinant of an element's matrix from
the character at the element and at its square.

Hint. Compare the square of a trace with the trace of a square.

Solution. For rows (a, b) and (c, d), squaring the trace gives
{lit}`tr(M)² = a² + 2ad + d²`. Taking the trace after squaring gives
{lit}`tr(M²) = a² + 2bc + d²`. Subtraction
therefore gives twice the determinant. The representation law identifies
the squared matrix with the matrix of the squared group element.
-/

theorem recoverDeterminant (a : G) :
    2 * det (R.mat a) = character R a * character R a - character R (a * a) := by
  unfold character
  rw [R.prod]
  simp only [det, trace, product]
  grind

/-!
Example. A quarter turn has rows (0, −1) and (1, 0). Recover its
determinant from two traces.

Proof. The trace is zero. Two quarter turns give a half turn with
both diagonal entries −1, so the trace of the square is −2. The
difference 0² − (−2) is 2. Dividing by 2 is legitimate over the
rationals and gives determinant one. The diagonal formula confirms it.
-/

def turn : Matrix := ⟨0, -1, 1, 0⟩

theorem turnCheck : trace turn = 0 ∧ trace (product turn turn) = -2 ∧
    det turn = 1 ∧ (trace turn * trace turn - trace (product turn turn)) / 2 = 1 := by
  decide +kernel

/-!
Exercise. Can the determinant vanish on a group representation?

Hint. Apply the determinant law to an element and its inverse.

Solution. Their determinants multiply to the determinant at the
identity, which is one. A zero determinant would make this same
product zero.
-/

theorem determinantNonzero (a : G) : det (R.mat a) ≠ 0 := by
  intro h
  have e := (determinantLaw R).2 a a⁻¹
  rw [invR, (determinantLaw R).1, h] at e
  grind

/-!
Workshop. The character and determinant give two measurements of
every step. Can these measurements together detect the identity?

Hint. Compare the unit step with the stationary step in the shear
representation.

Solution. The unit step has trace two by Lesson 17. Its determinant
is 1 · 1 − 1 · 0 = 1. Both numbers agree with the corresponding
values at the identity, yet the upper right entry is different.
Thus even these two measurements together can lose information.
-/

theorem sameMeasurements :
    character shear ⟨1⟩ = character shear 1 ∧
    det (shear.mat ⟨1⟩) = det (shear.mat 1) ∧ shear.mat ⟨1⟩ ≠ shear.mat 1 := by
  rw [shear.unit]
  exact ⟨(traceTwoOutsideKernel.1 _).trans (traceTwoOutsideKernel.1 _).symm,
    by decide +kernel, traceTwoOutsideKernel.2⟩

/-!
[Verification and proof index](books/AbstractAlgebra.pdf#page=51)
-/

end MathBooks.AbstractAlgebra
