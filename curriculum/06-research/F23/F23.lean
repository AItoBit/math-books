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


/-!
# 2. A loop and a swap

Put the types themselves in the role of points. Over each type X place X as its own fiber. Transport in this family takes an equality of types to a function between them. We call the function carry. There is another way to compare types. An isomorphism here consists of a forward map, a backward map and two laws saying that travel in either order returns the starting element.

The univalence question asks us to compare identifications with equivalences. To test a proposed comparison we can ask a particularly modest question. Can the forward map of every isomorphism be obtained by transport? We will answer this for the ordinary equality of Lean. The distinction between that equality and a path type capable of retaining different loops is essential.
-/

def carry {U V : Type u} (p : U = V) : U → V :=
  move (fun T => T) p

structure Iso (U V : Type u) where
  go : U → V
  back : V → U
  left : ∀ a, back (go a) = a
  right : ∀ b, go (back b) = b

/-!
**Proposition 2.1 · A canonical comparison.** For every equality p of types U and V there is an isomorphism with forward function carry p and backward function carry along the reversed equality.

**Proof.** Use the two indicated functions. For the first inverse law, induct on p, leaving the point of U free. Both moves reduce to the identity. For the second law make the same reduction with the point now taken in the varying target V. Finally the specified fields are exactly the chosen functions by construction.
-/

theorem comparison {U V : Type u} (p : U = V) :
    ∃ e : Iso U V, e.go = carry p ∧ e.back = carry p.symm := by
  refine ⟨⟨carry p, carry p.symm, ?_, ?_⟩, rfl, rfl⟩
  · cases p
    intro a
    rfl
  · cases p
    intro b
    rfl

/-!
**Lemma 2.2 · What Lean forgets.** For any type U and any proof p of U equal to U, carry p equals the identity function.

**Proof.** The two endpoints are already fixed. The relevant rule is proof irrelevance in Lean. Proofs of the same proposition are indistinguishable. In particular p equals the reflexive proof of this very proposition. Substitute reflexivity in carry and reduce. This use of proof irrelevance is precisely what one cannot silently export to arbitrary notions of path.
-/

theorem forget (U : Type u) (p : U = U) : carry p = id := by
  have h : p = (rfl : U = U) := Subsingleton.elim _ _
  rw [h]
  rfl

/-!
**Exercise 2.3 · An obstruction at two points.** A Boolean has two possible values, false and true. Negation exchanges them. Construct a Boolean isomorphism whose forward function differs from carry p for every proof p of Bool equal to Bool.

**Solution.** Choose negation in both directions. Two negations restore each input, as is seen separately on false and true. Suppose the forward map were carry p. The lemma identifies it with the identity. Evaluating that function equality at false would identify true with false, which are distinct constructors. This obstructs even the modest comparison question for native equality. It leaves the univalence of other foundations untouched.
-/

theorem missing :
    ∃ e : Iso Bool Bool, ∀ p : Bool = Bool, e.go ≠ carry p := by
  have twice (b : Bool) : (!(!b)) = b := by cases b <;> rfl
  refine ⟨⟨Bool.not, Bool.not, twice, twice⟩, ?_⟩
  intro p he
  rw [forget] at he
  have absurdity : true = false := congrFun he false
  cases absurdity

/-!
# 3. Keeping track of a point

Instead of discarding the swap, let us keep an isomorphism as data and ask what information can travel with it. A pointed type is a type with one distinguished element. A pointed isomorphism from U with point a to V with point b is an isomorphism whose forward map sends a to b. This extra requirement is a small instance of a structural constraint.

Given a type U and a point a, consider the predicate on U that says that the input is a. What should the corresponding predicate on V be? A useful answer should tell us how to evaluate the predicate even on a point of V presented without an explicit preimage.
-/

variable {U V W : Type u}

def push (e : Iso U V) (P : U → Prop) (v : V) : Prop :=
  P (e.back v)

def Pointed (e : Iso U V) (a : U) (b : V) : Prop :=
  e.go a = b

/-!
**Theorem 3.1 · Transporting a singleton.** For an isomorphism e and points a and b, e is pointed exactly when the push of the predicate of equality to a holds precisely at b.

**Proof.** Suppose e sends a to b. If the backward image of v equals a, applying the forward map and cancelling gives v equal to b. Conversely at b, substitute the forward image of a and cancel in the other order. For the reverse implication evaluate the proposed predicate description at the forward image of a. The backward image is a, so that point must equal b.
-/

theorem singleton (e : Iso U V) (a : U) (b : V) :
    Pointed e a b ↔ ∀ v, push e (fun x => x = a) v ↔ v = b := by
  constructor
  · intro h v
    change e.back v = a ↔ v = b
    constructor
    · intro k
      exact (e.right v).symm.trans ((congrArg e.go k).trans h)
    · intro k
      rw [k, ← show e.go a = b from h, e.left]
  · intro h
    exact (h (e.go a)).mp (e.left a)

/-!
**Exercise 3.2 · Chaining comparisons.** Suppose e identifies U with V and d identifies V with W by isomorphisms. Build a composite whose forward map is d after e and for which every predicate pushed once along the composite agrees pointwise with the result of pushing first along e and then along d.

**Solution.** To return from W, undo d first and then e. Starting in U, cancel the middle pair of d maps and then the e maps. Starting in W, cancel the e maps first and then the d maps. This supplies the two inverse laws. At a point of W, both prescriptions test the original predicate on the point obtained by those same two backward steps. Even the order of evaluation is identical.
-/

theorem compose (e : Iso U V) (d : Iso V W) :
    ∃ c : Iso U W, c.go = d.go ∘ e.go ∧
      ∀ P w, push c P w ↔ push d (push e P) w := by
  refine ⟨⟨fun x => d.go (e.go x), fun w => e.back (d.back w),
    ?_, ?_⟩, rfl, fun _ _ => Iff.rfl⟩
  · intro x
    rw [d.left, e.left]
  · intro w
    rw [e.right, d.right]


/-!
# 4. An identity principle for predicates

Chapter 2 showed that a swap carries more information than a proof of native equality. But some structures really are determined by what they assert at each point. We can investigate this positive case without postulating a new rule for the equality of types.

Fix a type U. A predicate P on U selects those inputs x for which P x holds. Two predicates are extensionally equivalent if each selected input for either predicate is also selected for the other. The question is whether this criterion gives an actual equality of predicates. Two principles of Lean will enter. Propositional extensionality converts logical equivalence to equality of propositions. Function extensionality converts pointwise equality to equality of functions.

**Theorem 4.1 · Equality on a fixed base.** For predicates P and Q on U, equality of the predicates is equivalent to logical equivalence of their values at every input.

**Proof.** Given equality, substitute one predicate for the other. Each required logical equivalence now relates a proposition to itself. Conversely take the logical equivalence at an arbitrary x and use propositional extensionality there. We have equality at every input, so function extensionality supplies equality of the predicates. The domain has remained U throughout.
-/

theorem predicateIdentity (P Q : U → Prop) :
    P = Q ↔ ∀ x, P x ↔ Q x := by
  constructor
  · intro h
    cases h
    exact fun _ => Iff.rfl
  · intro h
    funext x
    exact propext (h x)

/-!
**Theorem 4.2 · Changing the base.** Let e be an isomorphism from U to V, P a predicate on U and Q a predicate on V. The push of P along e equals Q exactly when P at each x agrees logically with Q at the forward image of x.

**Proof.** Suppose first that the predicates on V are equal. Evaluate the equality at the forward image of x. Expanding push and cancelling the backward map after the forward map gives the desired equivalence. Conversely take v in V and use the given equivalence at its backward image. Now cancellation in the opposite order returns v. Apply the fixed-base theorem on V to the resulting pointwise equivalences.
-/

theorem changeBase (e : Iso U V) (P : U → Prop) (Q : V → Prop) :
    push e P = Q ↔ ∀ x, P x ↔ Q (e.go x) := by
  rw [predicateIdentity]
  unfold push
  constructor
  · intro h x
    have atImage := h (e.go x)
    rw [e.left] at atImage
    exact atImage
  · intro h v
    have atPreimage := h (e.back v)
    rw [e.right] at atPreimage
    exact atPreimage

/-!
**Exercise 4.3 · Which predicates survive the swap?** Let e be any Boolean isomorphism with forward map negation. Show that pushing a predicate P along e returns P exactly when P false and P true are logically equivalent.

**Solution.** Translate equality by the change-of-base theorem. At false the condition is precisely the equivalence in the question. At true the condition is its reverse, so one implication in each direction already handles both inputs. This describes the invariant predicates without deciding whether either proposition holds.
-/

theorem survives (e : Iso Bool Bool) (swap : e.go = Bool.not)
    (P : Bool → Prop) : push e P = P ↔ (P false ↔ P true) := by
  rw [changeBase, swap]
  constructor
  · exact fun h => h false
  · intro h x
    cases x
    · exact h
    · exact h.symm


/-!
# 5. When every fiber is contractible

Imagine that for each input we are given an output together with a reason why it is the only possible one. How much data does this give us? The answer depends on the form of the word given. An assertion that something exists and a package that contains it have different uses in Lean.

A contraction of a type consists of a center and an identification of the center with each point. We call a type equipped with this data contractible. For a function f from U to V the fiber over y is the type of inputs x equipped with a proof that f x equals y. The dot notation val and property projects the input and its proof from this subtype. These are ordinary Lean subtypes with proposition-valued equality.
-/

structure Contraction (T : Type u) where
  center : T
  reach : ∀ x, center = x

def Fiber (f : U → V) (y : V) := {x : U // f x = y}

/-!
**Theorem 5.1 · Extracting the return trip.** Given a function f and a specified contraction of each fiber, there exists an isomorphism with forward map f.

**Proof.** At y return the input stored in the center over y. The proof packaged with that center says exactly that applying f after returning gives y. For the other direction, start with x and inspect the fiber over f x. It contains x with its reflexive certificate. The contraction identifies the center with this particular point. Projecting the equality to the input coordinate proves that returning after applying f gives x. Both directions use supplied data, without a choice of unspecified witnesses.
-/

theorem fromFibers (f : U → V) (c : ∀ y, Contraction (Fiber f y)) :
    ∃ e : Iso U V, e.go = f := by
  refine ⟨⟨f, fun y => (c y).center.val, ?_, ?_⟩, rfl⟩
  · intro x
    exact congrArg Subtype.val ((c (f x)).reach ⟨x,rfl⟩)
  · intro y
    exact (c y).center.property

/-!
**Proposition 5.2 · Contracting the fiber of an isomorphism.** For any isomorphism e and point y, the fiber of its forward map over y has a contraction centered at the backward image of y with the right inverse certificate.

**Proof.** Take the specified center. A second point in the fiber consists of an x with a proof that the forward image of x is y. Replace y by that image in the first coordinate of the center. The left inverse law then gives x. Equality of input coordinates suffices for equality of these subtype elements, since the remaining fields are proofs of propositions in Lean. This final step is specific to the chosen presentation of fibers.
-/

theorem toFibers (e : Iso U V) (y : V) :
    ∃ c : Contraction (Fiber e.go y), c.center = ⟨e.back y, e.right y⟩ := by
  refine ⟨⟨⟨e.back y, e.right y⟩, ?_⟩, rfl⟩
  rintro ⟨x,h⟩
  apply Subtype.ext
  change e.back y = x
  rw [← h, e.left]

/-!
**Exercise 5.3 · The total space.** A dependent pair consists of an index and an element of the fiber at that index. Suppose a type U has a contraction and every type B x has a contraction. Build a contraction of the type of all dependent pairs with first coordinate in U and second coordinate in B at that first coordinate.

**Solution.** Use the base center as the first coordinate and the center above it as the second. To reach an arbitrary pair, first identify its base coordinate with the base center. Equality induction changes the type of the second coordinate along with the first. Now both second coordinates lie in the very same fiber. Apply its contraction and map that equality into dependent pairs with the first coordinate fixed. Direct comparison of the two second coordinates before the base change would be ill-typed in general.
-/

theorem total (B : U → Type v) (c : Contraction U)
    (d : ∀ x, Contraction (B x)) :
    ∃ t : Contraction (Sigma B), t.center = ⟨c.center,(d c.center).center⟩ := by
  refine ⟨⟨⟨c.center,(d c.center).center⟩, ?_⟩, rfl⟩
  rintro ⟨x,b⟩
  have h := c.reach x
  cases h
  exact congrArg (Sigma.mk c.center) ((d c.center).reach b)

end F23
