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

## How to read this book

Mark the left-hand box. A photograph before and after an interchange will answer some questions, but a record of the journey will answer more. By the end of Chapter 2 you can prove that Lean's ordinary equality of types cannot record this journey. Chapter 18 will show that the same interchange forces a univalent universe to have a nontrivial loop. Chapter 26 will let you calculate both loops of a two-point set in a precise groupoid model. These conclusions belong to different mathematical settings. The point of the book is to learn to move between them without losing track of the difference.

This is a research-level course for readers comfortable with mathematical proofs. Experience with algebra, topology or type theory will help with the later applications. No experience of running Lean is required to follow the mathematics. Read a statement, cover its proof and try to identify the type of each intermediate expression. In a diagram, check the two endpoints before comparing routes. When an exercise asks for a construction, write down what you must return before trying to prove any of its properties.

**The path through the book.** Chapters 1–12 develop transport, extensionality and the singleton criterion. Chapters 13–19 state univalence, derive its induction rule and use it to study dependent functions and subuniverses. Chapters 20–28 construct a groupoid of sets with its decoding family. Chapters 29–36 apply the structure identity principle to algebra and clocks.

**Three applications.** Chapters 37–42 compute what a trip around a circle can record. Chapters 43–48 study how isomorphisms of objects become paths in a univalent category. Chapters 49–54 classify families of torsors. To study any one of these applications in isolation, first read Chapters 13–16 and 20–23. The torsor chapters also use the viewpoint on a choice of origin developed for clocks.

**Further study.** Chapters 55–66 investigate constructive logic, the classification of families and the universal properties of reflection and factorization. The final chapters return to the computation of transport. The closing reading guide gives references and a subject index.

## Two kinds of evidence

In the mathematical text, a path can itself carry information. Where we reason in intensional type theory we name the principles in use, including univalence and the circle eliminator. Those arguments stand on their own. In the Lean listings, the symbol = always means ordinary Lean equality. To retain information we introduce explicit types of reports, arrows and structures. In particular the proof of a result about a groupoid in Lean does not certify an informal proof about all higher types. The scope of the formal claim is its displayed signature.

Every numbered theorem, lemma, proposition, corollary, example and exercise is followed by its argument and a checked declaration. Read a colon in a declaration as specifying the type of the preceding term. A binder beginning with ∀ asks for a result at each input. The symbol ∃ introduces an existence proposition. Angle brackets assemble components of a record or a witness and its certificate. A command beginning with have supplies an intermediate fact. The tactic cases exposes constructors or performs equality induction, rw substitutes using an equality, and rfl closes an equality by computation. The command exact gives a term of the required type.

A first pass can skip the listings. On a second pass, compare each use of cancellation with its line of code. Ask in particular when two fields agree merely because they are proofs. This question detects many attempted transfers of an argument from one foundation to another.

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

/-!
# 6. Paths in a total space

Imagine a list of length n stored together with its length. A client requests a list of length m. Even if the stored length and the requested length agree by a theorem, the type checker may see two different expressions. What exactly must the client do before comparing lists?

Write B for the family of lists of the prescribed length. A record has the form ⟨x, b⟩ with x in the base A and b in B x. The dependent pair type Sigma B is called the total space. We use first and second projections, written as .1 and .2 in Lean. The second projection lands in a type determined by the first. In particular the expression equating b in B x directly with c in B y need not even be a proposition.

## A comparison over a path

Take an identification p from x to y. A path over p from b to c will mean an identification of the transport of b along p with c. Now the two sides live together in B y. One could equally well bring c back to x, as we will see. We shall read a sequence of paths from left to right, so that the first factor of a composite is traversed first.
-/

def depOver (B : A → Type v) (p : x = y) (b : B x) (c : B y) : Prop :=
  move B p b = c

/-!
**Lemma 6.1 · Turning around.** A path from b to c over p exists exactly when a path from c to b over the reverse of p exists.

**Proof.** Allow y, p and c to vary. On the reflexive path, c has moved into the same type as b. Both transport operations reduce to the identity. The two assertions then differ just by symmetry of equality.
-/

theorem depReverse (B : A → Type v) (p : x = y)
    (b : B x) (c : B y) : depOver B p b c ↔ depOver B p.symm c b := by
  cases p
  exact eq_comm

/-!
**Lemma 6.2 · Joining two lifts.** Suppose b is joined to c over p and c to d over q. Then b is joined to d over the composite of p and q.

**Proof.** Start with b transported along the composite. By Exercise 1.2 in reverse, first transport b along p and then transport the result along q. Apply transport along q to the equality in the first hypothesis. Its target is now the transport of c along q, which the second hypothesis identifies with d. The middle step explains the need for the action of a function on an equality.
-/

theorem depJoin (B : A → Type v) (p : x = y) (q : y = z)
    {b : B x} {c : B y} {d : B z}
    (h : depOver B p b c) (k : depOver B q c d) :
    depOver B (p.trans q) b d := by
  exact (itinerary B p q b).symm.trans ((congrArg (move B q) h).trans k)

/-!
**Exercise 6.3 · The end of a lift.** Fix x, y, p and b. Prove that there is a unique possible endpoint c of a path starting at b over p. Which part of the argument uses fixed p?

**Solution.** Use the transport of b itself. It satisfies the condition by reflexivity. Every proposed endpoint comes with an equality from this same transport to the proposed point. Reverse that equality to obtain the usual uniqueness convention. With two different base paths, the two transported values need not have the same description. The proof relies on having a single expression for both.
-/

theorem depLiftEnd (B : A → Type v) (p : x = y) (b : B x) :
    ∃ c : B y, depOver B p b c ∧ ∀ d, depOver B p b d → d = c := by
  exact ⟨move B p b, rfl, fun _ h => Eq.symm h⟩

/-!
## Reassembling the pair

Projecting a path of pairs to the base supplies a path p. Projecting to the second coordinate is subtler. The second projection is a section of the family on the total space that assigns B x to ⟨x, b⟩. One can use Theorem 1.1 on that section or eliminate the path of pairs directly.

**Theorem 6.4 · Equality of dependent pairs.** For s and t in the total space of B, the pairs are equal if and only if there exists a path p between their first coordinates with a path between their second coordinates over p.

**Proof.** From an equality of pairs take its image under the first projection. Induction on the original equality leaves a reflexive base path and identical second coordinates. Conversely expose both pairs, eliminate p with the target coordinate free, and use the supplied path over p. This is now an ordinary equality of the second coordinates. Apply the constructor with first coordinate fixed to this equality.
-/

theorem depPairCriterion (B : A → Type v) (s t : Sigma B) :
    s = t ↔ ∃ p : s.1 = t.1, depOver B p s.2 t.2 := by
  constructor
  · intro h
    refine ⟨congrArg Sigma.fst h, ?_⟩
    cases h
    rfl
  · cases s with
    | mk a b =>
      cases t with
      | mk a' c =>
        rintro ⟨p, h⟩
        change a = a' at p
        cases p
        exact congrArg (Sigma.mk a) h

/-!
The existential in this statement lives in Prop. The usual higher version compares a path type with a dependent sum whose first component is itself a path. A proof of mere logical equivalence would be insufficient there. Keep an eye on which kind of pair carries the comparison.

**Corollary 6.5 · Returning to one fiber.** For b and c in B x, equality of the pairs with first coordinate x is equivalent to equality of b and c in Lean.

**Proof.** The pair criterion provides a loop at x and a comparison over it. Lean identifies that loop with reflexivity by proof irrelevance. After substitution, the comparison says precisely that b equals c. In the other direction use the reflexive base path. The first direction reveals why higher paths can complicate the inclusion of one fiber into a total space.
-/

theorem depOneFiber (B : A → Type v) (b c : B x) :
    (⟨x,b⟩ : Sigma B) = ⟨x,c⟩ ↔ b = c := by
  rw [depPairCriterion]
  constructor
  · rintro ⟨p, h⟩
    have e : p = (rfl : x = x) := Subsingleton.elim _ _
    rw [e] at h
    exact h
  · exact fun h => ⟨rfl, h⟩

/-!
**Exercise 6.6 · Recover a record from its key.** Let s be a section of B. Prove that a record r equals the record built from y and s at y if and only if its key equals y and its stored value already agrees with s at its own key.

**Solution.** Given equality, substitute the record built from y. Both tests reduce to reflexivity. Conversely use the supplied key equality for the first coordinate in Theorem 6.4. Transport the stored value after replacing it by s at the old key. The section law finishes the comparison. The second test can therefore be performed locally, before moving the record.
-/

theorem depRecord (B : A → Type v) (s : (a : A) → B a) (r : Sigma B)
    (y : A) : r = ⟨y,s y⟩ ↔ r.1 = y ∧ r.2 = s r.1 := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨p, h⟩
    apply (depPairCriterion B _ _).mpr
    exact ⟨p, (congrArg (move B p) h).trans (sectionLaw B s p)⟩

/-!
**Exercise 6.7 · A misleading projection.** A colleague claims that equal keys always identify two records. Find a counterexample even with a contractible base.

**Solution.** Take the base to be the one-point type Unit and the family to be constantly Bool. The sole point supplies a contraction by case analysis. Store false and true at that point. Equality of the records would imply equality of the Boolean entries by Corollary 6.5, contradicting distinctness of the constructors.
-/

theorem depLostEntry :
    ∃ (_ : Contraction Unit) (s t : Sigma (fun _ : Unit => Bool)),
      s.1 = t.1 ∧ s ≠ t := by
  refine ⟨⟨(), fun x => by cases x; rfl⟩, ⟨(),false⟩, ⟨(),true⟩, rfl, ?_⟩
  intro h
  have k := (depOneFiber (x := ()) (fun _ => Bool) false true).mp h
  cases k

/-!
# 7. Naturality and homotopy

A rule f can process a changing input in two senses. It produces an output at each input, and it takes each identification of inputs to an identification of outputs. In Lean the latter operation is congrArg, often called the action on paths and written as ap in mathematical accounts. Suppose we have two rules and a pointwise comparison H from f to g. Do the comparisons at different inputs fit together?

A homotopy from f to g assigns to every x an identification H x from f x to g x. The ambient identity type matters. Here these identifications are Lean proofs. In the next calculation we deliberately use a proof that also describes how to fill a square when paths carry information.
-/

def depHom (f g : U → V) : Prop := ∀ a, f a = g a

/-!
## Reading a square

Start at f x, finish at g y. The upper and lower edges are the actions of f and g on p from x to y. The left and right edges are H x and H y. Across then down gives one expression. Down then across gives another. If either composite fails to type check, inspect the corner shared by its factors.

**Figure 7 · Naturality.** Start at f x and finish at g y. Moving right first applies f to the input path. Moving down first compares the two functions at the starting input.

**Lemma 7.1 · Action on a composite.** For f on A and composable paths p and q in A, the action of f on their composite is the composite of its actions on p and q, in that order.

**Proof.** Eliminate the first path with the starting point of the second varying. Eliminate the second path next. All three actions are reflexive paths and their indicated composites reduce to reflexivity.
-/

theorem depMapChain (f : A → V) (p : x = y) (q : y = z) :
    congrArg f (p.trans q) = (congrArg f p).trans (congrArg f q) := by
  cases p
  cases q
  rfl

/-!
**Theorem 7.2 · Naturality of a homotopy.** Given a homotopy H from f to g and a path p from x to y, the action of f on p followed by H y agrees with H x followed by the action of g on p.

**Proof.** Eliminate p. Both horizontal paths become reflexive. What remains is the comparison of a reflexive path followed by H x with H x followed by a reflexive path. Prove this unit calculation for a path between arbitrary endpoints by induction on that path. Specialize it to H x. The extra generality in the unit calculation avoids an induction with both endpoints already prescribed.
-/

theorem depNatural (f g : A → V) (H : depHom f g) (p : x = y) :
    (congrArg f p).trans (H y) = (H x).trans (congrArg g p) := by
  have unitLaw {a b : V} (r : a = b) : rfl.trans r = r.trans rfl := by
    cases r
    rfl
  cases p
  exact unitLaw (H x)

/-!
**Exercise 7.3 · Recovering the lower edge.** In the preceding square express the action of g on p using the upper edge and the two vertical edges. Verify the order by writing the starting vertex of each factor.

**Solution.** Begin at g x. Return along the reverse of H x to f x, go across to f y and finish at g y. Use naturality to replace the last two factors by the left and lower edges. The first edge now cancels with the left edge. For the cancellation step generalize to a path r followed by an arbitrary path s, and eliminate both in turn.
-/

theorem depReadEdge (f g : A → V) (H : depHom f g) (p : x = y) :
    congrArg g p = (H x).symm.trans ((congrArg f p).trans (H y)) := by
  have cancel {a b c : V} (r : a = b) (s : b = c) :
      s = r.symm.trans (r.trans s) := by
    cases r
    cases s
    rfl
  exact (cancel (H x) (congrArg g p)).trans
    (congrArg (fun q : f x = g y => (H x).symm.trans q)
      (depNatural f g H p).symm)

/-!
For a loop at x the two vertical edges coincide. The formula just obtained is called conjugation. If the two basepoints f x and g x differ, even the loop types being compared have different labels. A direct equality between their loops would then have the wrong type. In Lean proof irrelevance trivializes loops at a fixed point, but it does nothing to repair incompatible endpoints.

## Moving the whole comparison

The operation of composing on one side with a fixed map is called whiskering. Precomposition simply chooses where to evaluate H. Postcomposition uses the action on paths. Doing both allows one to place a known comparison inside a larger expression.

**Proposition 7.4 · Substitution into a context.** Given H from f to g, an input map k and an output map l, the composites that first apply k, then f or g, then l are homotopic.

**Proof.** At input a use H at k a and apply l to both ends. Its source and target are the required composites evaluated at a.
-/

theorem depContext (f g : U → V) (H : depHom f g) (k : A → U) (l : V → W) :
    depHom (l ∘ f ∘ k) (l ∘ g ∘ k) := by
  intro a
  exact congrArg l (H (k a))

/-!
**Theorem 7.5 · Comparing two returns.** Suppose f goes from U to V, r goes back with r after f homotopic to the identity, and s goes back with f after s homotopic to the identity. Then r is homotopic to s.

**Proof.** We need a single expression on which both cancellation rules can act. At y insert f applied to s y under r. This costs the reverse of the second comparison, acted on by r. Now the first comparison at s y removes r after f and leaves s y. The calculation uses opposite sides of f, once each.
-/

theorem depTwoReturns (f : U → V) (r s : V → U)
    (L : depHom (r ∘ f) id) (R : depHom (f ∘ s) id) : depHom r s := by
  intro y
  exact (congrArg r (R y).symm).trans (L (s y))

/-!
**Exercise 7.6 · Patching one-sided inverses.** With the hypotheses of Theorem 7.5 construct an isomorphism using r as the actual return function. Which inverse law still needs proof?

**Solution.** The left inverse law was supplied. For the right inverse law apply f to the comparison of r y with s y and then use the given right inverse law for s. The constructor takes two maps and two pointwise comparisons. It asks for no further coherence in this Lean experiment.
-/

theorem depPatch (f : U → V) (r s : V → U)
    (L : depHom (r ∘ f) id) (R : depHom (f ∘ s) id) :
    ∃ e : Iso U V, e.go = f ∧ e.back = r := by
  refine ⟨⟨f, r, L, ?_⟩, rfl, rfl⟩
  intro y
  exact (congrArg f (depTwoReturns f r s L R y)).trans (R y)

/-!
**Exercise 7.7 · Why the sides matter.** Give a function with two left inverses which are not homotopic.

**Solution.** Embed the one-point type into the Booleans and there is only one function back. To permit a choice on the complement we need at least two potential return values. Use the inclusion of Bool into Option Bool by some. Both returns strip some. At the unused value none one returns false and the other true. The proposed homotopy at none would identify the two constructors of Bool.
-/

theorem depUnequalReturns :
    ∃ r s : Option Bool → Bool,
      depHom (r ∘ some) id ∧ depHom (s ∘ some) id ∧ ¬ depHom r s := by
  refine ⟨fun b => b.getD false, fun b => b.getD true,
    fun _ => rfl, fun _ => rfl, ?_⟩
  intro h
  have fail : false = true := h none
  cases fail

/-!
# 8. Extensionality for sections

Two algorithms accept a key a and return a value in B a. One computes directly, the other decodes a stored value. A proof that they return equal values at every key lets a client exchange them inside a single evaluation. But a client might take the algorithm itself as an argument. We want an equality in the type of sections, so that even this client can use substitution.

## Two directions and two computations

For a section s and a key a, evaluation sends s to s a. Applying this operation to an equality of sections gives a pointwise equality, called happly in accounts of homotopy type theory. Function extensionality supplies a return map. In Lean it is available as funext, including for dependent functions. We have already used its nondependent instance in Chapter 4.

**Theorem 8.1 · Sections determined by values.** Two sections of the same family are equal exactly when their values at every index are equal.

**Proof.** In the forward direction apply evaluation at each index to the given equality. In the reverse direction apply dependent function extensionality to the whole collection of pointwise equalities. The family is fixed, so both values at any particular key have the same type.
-/

theorem depByValues (B : A → Type v) (s t : (a : A) → B a) :
    s = t ↔ ∀ a, s a = t a := by
  constructor
  · exact fun p a => congrFun p a
  · exact fun h => funext h

/-!
**Proposition 8.2 · The round trips.** Start with pointwise comparison h of two sections. Apply function extensionality and evaluate at any a. The resulting proof equals h at a. Conversely evaluating an equality p everywhere and reassembling the answers gives p.

**Proof.** In the first assertion both terms prove the same equality of elements of B a. In the second they prove the same equality of sections. Proof irrelevance gives each conclusion. This proves equalities of proofs. It makes no claim about which expressions the evaluator reduces by computation.
-/

theorem depExtRound (B : A → Type v) (s t : (a : A) → B a)
    (h : ∀ a, s a = t a) (p : s = t) :
    (∀ a, congrFun (funext h) a = h a) ∧
    funext (fun a => congrFun p a) = p := by
  exact ⟨fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-!
In a theory of higher identities, function extensionality is commonly stated by asking that evaluation on paths be an equivalence. Merely comparing truth values would lose the two computations as data. Our short proof signals exactly where the ambient logic intervened.

## Assembling local information

Suppose each key has a preferred answer with a specified comparison to every other possible answer. There is a canonical algorithm, namely the one that returns the preferred answer at each key. The next theorem says how much freedom is left in choosing the algorithm as a whole.

**Theorem 8.3 · Weak function extensionality.** A dependent product of types equipped with contractions has a contraction centered at the section of centers.

**Proof.** At a choose the center supplied in the fiber B a. Given another section s, compare that center with s a by the contraction in the fiber. Apply function extensionality to the resulting family of comparisons. No selection from existential propositions occurs.
-/

theorem depWeakExt (B : A → Type v) (c : ∀ a, Contraction (B a)) :
    ∃ d : Contraction ((a : A) → B a), d.center = fun a => (c a).center := by
  refine ⟨⟨fun a => (c a).center, ?_⟩, rfl⟩
  intro s
  exact funext fun a => (c a).reach (s a)

/-!
**Exercise 8.4 · Translating every answer.** Suppose B and C have the same keys, and for each key a an isomorphism e at a relates B a to C a. Construct an isomorphism of section types whose forward action uses these translations pointwise.

**Solution.** For a section of B apply the forward map at a to its value at a. Use the backward maps for the reverse construction. For each composite, evaluate at an arbitrary key and invoke the corresponding inverse law there. Applying function extensionality once to each collection of equalities produces both inverse laws on sections.
-/

theorem depTranslate (B C : A → Type v) (e : ∀ a, Iso (B a) (C a)) :
    ∃ d : Iso ((a : A) → B a) ((a : A) → C a),
      ∀ s a, d.go s a = (e a).go (s a) := by
  refine ⟨⟨fun s a => (e a).go (s a),
    fun t a => (e a).back (t a), ?_, ?_⟩, fun _ _ => rfl⟩
  · intro s
    exact funext fun a => (e a).left (s a)
  · intro t
    exact funext fun a => (e a).right (t a)

/-!
**Exercise 8.5 · Changing the keys.** Given an isomorphism e from U to V and a fixed answer type W, compare the tables from U to W with those from V to W. Find the forward and backward maps and prove they are inverse. Why should the forward map use the backward direction of e?

**Solution.** A client of the new table presents a key in V. To consult the old table we must first produce a key in U, so precompose with the backward map. In the reverse construction precompose with the forward map. For the first composite evaluate at a key of U and apply the old table to the left inverse law. For the other use the right inverse law at a key of V. Extensionality completes both computations.
-/

theorem depReindex (e : Iso U V) (W : Type v) :
    ∃ d : Iso (U → W) (V → W),
      d.go = (fun s => s ∘ e.back) ∧ d.back = (fun t => t ∘ e.go) := by
  refine ⟨⟨fun s => s ∘ e.back, fun t => t ∘ e.go, ?_, ?_⟩, rfl, rfl⟩
  · exact fun s => funext fun a => congrArg s (e.left a)
  · exact fun t => funext fun b => congrArg t (e.right b)

/-!
There is another way to change keys. If U and V are related by an actual equality of types, the function space itself is a family on types. Transport in that family should perform the reindexing we just discovered. This prediction about the direction of transport is worth testing before any use of univalence.

**Proposition 8.6 · Transport in the domain.** Given an equality p from U to V, transport of a function s from U to W in the family of maps into W gives s precomposed with carry along the reverse of p.

**Proof.** With U fixed eliminate p. Both occurrences of transport become identity operations. Precomposing a function with the identity gives that function by the function eta rule, so the reflexive case holds.
-/

theorem depTransportDomain (p : U = V) (s : U → W) :
    move (fun T => T → W) p s = s ∘ carry p.symm := by
  cases p
  rfl

/-!
**Exercise 8.7 · Transport at both ends.** Calculate transport of an endomorphism s of U in the family assigning each T the maps from T to itself, along p from U to V. Use the result to give a pointwise test for the transported map to agree with an endomorphism t of V.

**Solution.** A new input first goes back along p, then through s, then forward along p. Evaluate this prescription on a point already transported from U. The two inner transports cancel. For an exact proof eliminate p with V and t still variable. The formula for the transported function reduces to s itself, while the test becomes pointwise agreement of s with t. Theorem 8.1 supplies both directions.
-/

theorem depTransportEndo (p : U = V) (s : U → U) (t : V → V) :
    move (fun T => T → T) p s = carry p ∘ s ∘ carry p.symm ∧
    (move (fun T => T → T) p s = t ↔ ∀ x, carry p (s x) = t (carry p x)) := by
  cases p
  exact ⟨rfl, depByValues (fun _ => U) s t⟩

/-!
# 9. How much information survives?

A search procedure may deliver a witness, or it may only certify that a witness exists. Suppose two runs find different witnesses. A recipient who learns only that the search succeeded should have no observation that distinguishes the runs. Can we build a type with precisely this behavior?

## Three levels of information

A contractible type has a specified center and a path to every point. A type is a mere proposition when any two of its elements are equal. It may be empty. A type is a set in the sense of homotopy type theory when every identity type between two of its elements is a mere proposition. The three conditions are usually called truncation levels minus two, minus one and zero.

Read these descriptions with care in Lean. The sort Prop is part of the language. The condition of being a mere proposition is a property that a type such as Unit can have even when it lives outside Prop. We allow any sort as input to our test, so that we can apply the very same test to equalities.
-/

def depThin (T : Sort u) : Prop := ∀ a b : T, a = b

def depSet (T : Type u) : Prop := ∀ a b : T, depThin (a = b)

/-!
**Proposition 9.1 · Adding a witness.** For a fixed point a of T, the type T is a mere proposition exactly when it has a contraction centered at a.

**Proof.** If all points are equal, compare a to each point and assemble the contraction. Conversely, for any b and c, reverse the path from the center to b and follow the path from the center to c. This second argument works for any center.
-/

theorem depWithPoint (a : A) :
    depThin A ↔ ∃ c : Contraction A, c.center = a := by
  constructor
  · exact fun h => ⟨⟨a, h a⟩, rfl⟩
  · rintro ⟨c, _⟩ b d
    exact (c.reach b).symm.trans (c.reach d)

/-!
**Proposition 9.2 · Where the hierarchy stops in Lean.** With the native equality of Lean every type satisfies the set condition.

**Proof.** Fix the two endpoints. Both proposed elements of their identity type are proofs of the same proposition. Proof irrelevance identifies them. The endpoints themselves have not been identified. The argument also applies to a universe considered in the next universe.
-/

theorem depNativeLevel (T : Type u) : depSet T := by
  intro a b p q
  exact Subsingleton.elim p q

/-!
**Exercise 9.3 · Separating levels.** Give a mere proposition without a center and a set that fails to be a mere proposition.

**Solution.** Use Empty for the first test. Any purported pair of elements supplies an impossible first element, so the comparison exists vacuously. A contraction would supply a center, again impossible. For the second test use Bool. It satisfies the set condition by Proposition 9.2 and its two constructors are distinct.
-/

theorem depSeparate :
    (depThin Empty ∧ ¬ Nonempty (Contraction Empty)) ∧
    (depSet Bool ∧ ¬ depThin Bool) := by
  refine ⟨⟨(fun a => nomatch a), ?_⟩, depNativeLevel Bool, ?_⟩
  · rintro ⟨c⟩
    exact nomatch c.center
  · intro h
    have fail := h false true
    cases fail

/-!
## Collapsing distinctions

Form the quotient of A by the relation which relates every pair. We call it the support of A. Write depSeal for the map taking an element to its class. The notation Quot.mk constructs a class. The rule Quot.sound identifies classes when their representatives are related. To prove a proposition about every class one may use quotient induction and prove it for classes of representatives.

This construction takes place inside Lean. It provides a concrete model of the introduction and elimination rules we want at level minus one. In a higher theory such rules can instead be used to specify propositional truncation directly.
-/

def depSupport (A : Type u) := Quot (fun _ _ : A => True)

def depSeal (a : A) : depSupport A := Quot.mk _ a

/-!
**Lemma 9.4 · Indistinguishable successes.** The support of A is a mere proposition.

**Proof.** Take two classes. Induct on the first and then on the second to obtain representatives a and b. The relation holds by definition. Quotient soundness therefore identifies the two classes.
-/

theorem depAllSealed (A : Type u) : depThin (depSupport A) := by
  intro q r
  induction q using Quot.ind with
  | _ a =>
    induction r using Quot.ind with
    | _ b => exact Quot.sound (show True from trivial)

/-!
A map out of a quotient is specified on representatives together with a proof that related representatives have equal outputs. Lean calls this operation Quot.lift. For a mere proposition as target the required compatibility holds for every function. We specify both a map and its computation on the sealed inputs. The notation below makes the evidence that the target is a mere proposition explicit.
-/

def depDescend {D : Type v} (h : depThin D) (f : A → D) :
    depSupport A → D :=
  Quot.lift f (fun a b _ => h (f a) (f b))

/-!
**Theorem 9.5 · Universal property of support.** Given any mere proposition D and map f from A to D, there is a unique map g from the support of A to D whose value on each sealed a is f a.

**Proof.** Use quotient lifting with the comparison supplied by D. On a sealed input the defining computation for the lift returns f of the representative. For uniqueness let k be another such map. By function extensionality compare k and g on one class at a time. Quotient induction reduces the comparison to the prescribed computation on each representative.
-/

theorem depSupportRule {D : Type v} (h : depThin D) (f : A → D) :
    ∃ g : depSupport A → D, (∀ a, g (depSeal a) = f a) ∧
      ∀ k, (∀ a, k (depSeal a) = f a) → k = g := by
  refine ⟨depDescend h f, fun _ => rfl, ?_⟩
  intro k hk
  funext q
  induction q using Quot.ind with
  | _ a => exact hk a

/-!
**Exercise 9.6 · A precise loss test.** Allow any target D. Characterize those functions f from A to D for which the prescribed computation on sealed inputs can still be satisfied.

**Solution.** The condition is weak constancy, meaning that f a and f b agree for every pair of inputs. If g exists, apply it to the equality of any two sealed inputs and substitute the two computations. Conversely weak constancy itself supplies the compatibility proof for quotient lifting. With A empty the condition holds vacuously. No element of D needs to be chosen in that case.
-/

theorem depConstantTest {D : Type v} (f : A → D) :
    (∃ g : depSupport A → D, ∀ a, g (depSeal a) = f a) ↔
    ∀ a b, f a = f b := by
  constructor
  · rintro ⟨g, h⟩ a b
    exact (h a).symm.trans
      ((congrArg g (depAllSealed A (depSeal a) (depSeal b))).trans (h b))
  · intro k
    exact ⟨Quot.lift f (fun a b _ => k a b), fun _ => rfl⟩

/-!
The target in Exercise 9.6 is still a set for native equality. In a higher theory, constructing maps from a truncation into an arbitrary higher type raises further coherence questions. The quotient lift above checks one relation. Its use gives no general solution to those questions.

**Exercise 9.7 · Recovery and selection.** Show that a map from the support of Bool to Bool can be given, yet no such map recovers every original Boolean after sealing.

**Solution.** The constant function returning false supplies a map. Recovery would let the identity function factor through sealing. Exercise 9.6 would make it weakly constant, forcing false to equal true. A fixed default answer and recovery of the actual witness are different requirements.
-/

theorem depNoRecovery :
    Nonempty (depSupport Bool → Bool) ∧
    ¬ ∃ g : depSupport Bool → Bool, ∀ a, g (depSeal a) = a := by
  refine ⟨⟨fun _ => false⟩, ?_⟩
  intro h
  have fail : false = true := (depConstantTest (@id Bool)).mp h false true
  cases fail

/-!
**Theorem 9.8 · Support of a pair.** There is an isomorphism from the support of the product of U and V to the product of their supports. On a sealed pair the forward map returns the pair of sealed entries.

**Proof.** A pair of supports is a mere proposition by equality of both components. Hence the forward assignment extends by descent. To go back, first fix a in U and descend the assignment sending b to the sealed pair of a and b. This gives a function from the support of V into the support of the product. Any two such functions agree by function extensionality since the target is a mere proposition. Descend a second time, now in the first argument. Apply the resulting curried function to the two supplied classes. Both inverse laws hold because each side of the proposed isomorphism is a mere proposition.
-/

theorem depPairSeal (U V : Type u) :
    ∃ e : Iso (depSupport (U × V)) (depSupport U × depSupport V),
      ∀ a b, e.go (depSeal (a,b)) = (depSeal a,depSeal b) := by
  have thin : depThin (depSupport U × depSupport V) := by
    intro x y
    exact Prod.ext (depAllSealed U _ _) (depAllSealed V _ _)
  have maps : depThin (depSupport V → depSupport (U × V)) := by
    intro f g
    exact funext fun _ => depAllSealed (U × V) _ _
  let pair := depDescend maps (fun a : U =>
    depDescend (depAllSealed (U × V)) (fun b : V => depSeal (a,b)))
  refine ⟨⟨depDescend thin (fun p => (depSeal p.1,depSeal p.2)),
    fun p => pair p.1 p.2, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact fun _ => depAllSealed (U × V) _ _
  · exact fun _ => thin _ _

/-!
# 10. Embeddings and images

At a point y, a map f can fail to be invertible in two independent ways. There may be no preimage. There may be two genuinely different preimages. Chapter 9 gives us a device for detecting the first failure while ignoring the second. We shall use it to factor any function into a map that hits every target and a map that never identifies distinct points.

## Inspecting a single fiber

Call f an embedding if each fiber is a mere proposition. Call a family of elements in the supports of its fibers a certificate of surjectivity. Each entry in the family records success at just one target. Throughout this chapter a certificate is supplied as data in a type. This convention lets us follow the extraction of a function from unique preimages without using a choice principle.
-/

def depEmbed (f : U → V) : Prop := ∀ y, depThin (Fiber f y)

def depCover (f : U → V) := ∀ y, depSupport (Fiber f y)

/-!
**Theorem 10.1 · Embeddings and cancellation.** In the native setting, f is an embedding exactly when equality of f a and f b implies equality of a and b for every pair of inputs.

**Proof.** Given equality of the outputs, regard both inputs as elements of the fiber at f b. Apply the embedding condition and project to inputs. Conversely two points of one fiber give equalities to the same target. Compose one with the reverse of the other and cancel f. The resulting input equality suffices for equality of elements of a Lean subtype, since their remaining fields are proofs.
-/

theorem depCancellation (f : U → V) :
    depEmbed f ↔ ∀ a b, f a = f b → a = b := by
  constructor
  · intro e a b p
    exact congrArg Subtype.val (e (f b) ⟨a,p⟩ ⟨b,rfl⟩)
  · intro cancel y s t
    apply Subtype.ext
    exact cancel s.val t.val (s.property.trans t.property.symm)

/-!
The last step is the sensitive one. For a higher fiber the second coordinate is a path. Equality of first coordinates leaves a further task of the kind analyzed in Chapter 6. This explains why the fiber formulation of embedding is useful outside the world of sets.

**Theorem 10.2 · Recovering unique preimages.** Given an embedding f and a certificate of surjectivity for f, an isomorphism with forward map f exists.

**Proof.** At y the identity on its fiber takes values in a mere proposition. It therefore descends to a map from the support back into the fiber. Apply this map to the supplied certificate at y. The point recovered is a center because the whole fiber is a mere proposition. We have obtained an actual contraction in every fiber, so we can apply Theorem 5.1.
-/

theorem depUniquePreimage (f : U → V) (e : depEmbed f) (s : depCover f) :
    ∃ i : Iso U V, i.go = f := by
  apply fromFibers f
  intro y
  let c := depDescend (e y) id (s y)
  exact ⟨c, e y c⟩

/-!
**Exercise 10.3 · A certificate with no preference.** Give a map with a certificate of surjectivity which fails to be an embedding. Describe two different ways to make the certificate and prove the certificates equal.

**Solution.** Send both Booleans to the point of Unit. One family seals the witness false at every target and the other seals true. In each case the required output equation follows by eliminating the target in Unit. The certificates agree by function extensionality and thinness of each support. Cancellation would force false to equal true, ruling out an embedding.
-/

theorem depTwoCertificates :
    let f := fun _ : Bool => ()
    (∃ s t : depCover f, s = t) ∧ ¬ depEmbed f := by
  let f := fun _ : Bool => ()
  let cert : Bool → depCover f :=
    fun b y => depSeal (⟨b, by cases y; rfl⟩ : Fiber f y)
  constructor
  · exact ⟨cert false, cert true, funext fun y => depAllSealed (Fiber f y) _ _⟩
  · intro e
    have fail := (depCancellation f).mp e false true rfl
    cases fail

/-!
## A canonical intermediate type

When a target has several preimages, we would like a single point above that target. Keep the target and attach just the support of its fiber. This gives the image of f. The first map sends x to its output equipped with the sealed evidence furnished by x itself. The second projects to the target, so their composite computes to f.
-/

def depImage (f : U → V) := Sigma (fun y => depSupport (Fiber f y))

def depHit (f : U → V) (x : U) : depImage f :=
  ⟨f x, depSeal (⟨x,rfl⟩ : Fiber f (f x))⟩

def depInclude (f : U → V) (t : depImage f) : V := t.1

/-!
**Lemma 10.4 · The second factor is an embedding.** For every f the projection from its image to V is an embedding.

**Proof.** Use Theorem 10.1. Given equality of projected targets, use it as the first path in the dependent pair criterion. After transport both second coordinates lie in the same support, so Lemma 9.4 identifies them. This is the promised gain from sealing the witness in the image.
-/

theorem depImageProjection (f : U → V) : depEmbed (depInclude f) := by
  apply (depCancellation _).mpr
  intro a b p
  apply (depPairCriterion (fun y => depSupport (Fiber f y)) a b).mpr
  exact ⟨p, depAllSealed (Fiber f b.1) _ _⟩

/-!
**Theorem 10.5 · The first factor hits its image.** The map sending x to its canonical point of the image has a certificate of surjectivity, and the composite with projection equals f.

**Proof.** Fix an image point t. We have sealed evidence of a preimage of its first coordinate. We need sealed evidence of a preimage of the whole pair. The desired output is a mere proposition, so by descent it suffices to work with an actual preimage x of the first coordinate. By Lemma 10.4 and cancellation, the equality of outputs identifies the canonical point at x with t. Seal the resulting witness. Projection of a canonical point computes to the original output, proving the composite law.
-/

theorem depImageFactor (f : U → V) :
    Nonempty (depCover (depHit f)) ∧ depInclude f ∘ depHit f = f := by
  refine ⟨⟨?_⟩, rfl⟩
  intro t
  refine depDescend (depAllSealed (Fiber (depHit f) t)) ?_ t.2
  intro x
  have cancel := (depCancellation _).mp (depImageProjection f)
  exact depSeal (⟨x.val, cancel _ _ x.property⟩ : Fiber (depHit f) t)

/-!
## A diagonal determined by its boundary

Here is a test of whether the factorization has captured the right notions. Draw a square with a map s from U down to V, an embedding m from W down to A, an upper map f from U to W and a lower map g from V to A. Assume that m after f agrees with g after s. A diagonal d from V to W should make both triangles commute. To determine d at y, it seems we must choose an x lying over y. How can sealed evidence suffice?

**Theorem 10.6 · The diagonal exists.** In such a square, if s has a certificate of surjectivity and m is an embedding, there is a diagonal d satisfying both d after s equals f and m after d equals g.

**Proof.** Aim first for the second triangle. At y seek a point of the fiber of m over g y. This fiber is a mere proposition. Descend from a preimage x of y under s by sending it to f x, using commutativity and the given preimage equation as evidence. Projecting the resulting point to W defines d. Its certificate proves the second triangle pointwise. For the first triangle apply m to the proposed equation at x. The second triangle reduces the left side to g at s x, which commutativity identifies with m at f x. Cancel m and use function extensionality.
-/

theorem depDiagonal (s : U → V) (m : W → A) (f : U → W) (g : V → A)
    (c : depCover s) (e : depEmbed m) (square : ∀ x, m (f x) = g (s x)) :
    ∃ d : V → W, d ∘ s = f ∧ m ∘ d = g := by
  let lift (y : V) : Fiber m (g y) := depDescend (e (g y))
    (fun x : Fiber s y =>
      ⟨f x.val, (square x.val).trans (congrArg g x.property)⟩) (c y)
  refine ⟨fun y => (lift y).val, ?_, funext fun y => (lift y).property⟩
  funext x
  exact (depCancellation m).mp e _ _
    ((lift (s x)).property.trans (square x).symm)

/-!
**Exercise 10.7 · Is the diagonal forced?** Show that either triangle alone determines d among maps with the same boundary. For the first triangle use only the certificate for s. For the second use only the embedding condition on m.

**Solution.** If d and k agree after s, fix y and seek equality at y. This goal is a proposition, so quotient induction on the supplied class of preimages at y is permitted. Given x with s x equal to y, substitute that equality into agreement at x. If instead d and k agree after applying m, cancellation gives agreement at y immediately. In either case use function extensionality.
-/

theorem depForced (s : U → V) (m : W → A) (d k : V → W) :
    (depCover s → d ∘ s = k ∘ s → d = k) ∧
    (depEmbed m → m ∘ d = m ∘ k → d = k) := by
  constructor
  · intro c h
    funext y
    have fromClass (q : depSupport (Fiber s y)) : d y = k y := by
      induction q using Quot.ind with
      | _ x =>
        have atX : d (s x.val) = k (s x.val) := congrFun h x.val
        rw [x.property] at atX
        exact atX
    exact fromClass (c y)
  · intro e h
    exact funext fun y => (depCancellation m).mp e _ _ (congrFun h y)

/-!
# 11. The singleton criterion

We now turn the comparison of identities with other data into a geometric problem. Fix a point x of a type A. For each possible endpoint y we have a proposed type of comparisons B y, and at x a distinguished comparison b. Think of b as the comparison of x with itself that does nothing. We can send a path from x to y to a comparison by transporting b along it. When does this account for every comparison, with an inverse?

There is a change of viewpoint that removes the need to guess the inverse. Instead of looking at each B y in isolation, collect all possible endpoints and their comparisons into a single total space. Look for a contraction with center the pair ⟨x, b⟩. It will produce just the inverse we seek.

## A type for small paths

Our isomorphism structure compares types in one universe. A native equality is a proposition. We place the proof in a wrapper of the desired universe, using PLift to pass from Prop to a type and ULift to adjust its size. Each wrapper has a constructor taking one argument and a projection called down. This bookkeeping adds no choices of paths.
-/

def depToken (a b : A) : Type v := ULift.{v} (PLift (a = b))

def depReflexive (x : A) : depToken.{u,v} x x := ⟨⟨rfl⟩⟩

def depEncode (B : A → Type v) (b : B x) (y : A)
    (p : depToken.{u,v} x y) : B y :=
  move B p.down.down b

/-!
**Theorem 11.1 · The based path space.** For any x the total space of endpoints y equipped with a wrapped path from x to y has a contraction with center the pair of x and its reflexive path.

**Proof.** Take an arbitrary pair. Unpack the second coordinate to obtain an endpoint y and a path from x to y. Eliminate this path, keeping y variable. The target pair reduces to the center. There is no step that first fixes y to x and then tries to eliminate an arbitrary loop.
-/

theorem depBased (x : A) :
    ∃ c : Contraction (Sigma (depToken.{u,v} x)),
      c.center = ⟨x,depReflexive x⟩ := by
  refine ⟨⟨⟨x,depReflexive x⟩, ?_⟩, rfl⟩
  rintro ⟨y,⟨⟨p⟩⟩⟩
  cases p
  rfl

/-!
Compare the free endpoint here with the fixed endpoint in Lemma 2.2. Even if there are many paths ending back at x, a path in the total space is allowed to change its first coordinate. Contractibility of this larger space would not by itself collapse the loops in a higher theory.

**Lemma 11.2 · Moving the center.** Suppose the total space of B has a contraction c with arbitrary center. Then for every y and every d in B y there is a path from the pair ⟨x, b⟩ to ⟨y, d⟩.

**Proof.** The contraction goes from its own center to each of the given pairs. Reverse its path to the chosen pair at x and follow its path to the target pair. Thus an already supplied contraction can be used with any preferred starting point.
-/

theorem depRecenter (B : A → Type v) (b : B x) (c : Contraction (Sigma B))
    (y : A) (d : B y) : (⟨x,b⟩ : Sigma B) = ⟨y,d⟩ := by
  exact (c.reach ⟨x,b⟩).symm.trans (c.reach ⟨y,d⟩)

/-!
## Decoding by projection

Project the path of Lemma 11.2 to obtain a path from x to y. Its definition does not test whether d looks like a transported comparison. It simply follows the given contraction.
-/

def depDecode (B : A → Type v) (b : B x) (c : Contraction (Sigma B))
    (y : A) (d : B y) : depToken.{u,v} x y :=
  ⟨⟨congrArg Sigma.fst (depRecenter B b c y d)⟩⟩

/-!
**Lemma 11.3 · The projected path works.** For any path h from a dependent pair s to a pair t, transporting the second coordinate of s along the projection of h yields the second coordinate of t.

**Proof.** Let t and h vary and eliminate h. Projecting reflexivity gives reflexivity and transport then returns the initial second coordinate. Unlike a bare existence proof for a path of keys, this result addresses exactly the path selected by projection.
-/

theorem depProjected (B : A → Type v) (s t : Sigma B) (h : s = t) :
    move B (congrArg Sigma.fst h) s.2 = t.2 := by
  cases h
  rfl

/-!
**Theorem 11.4 · A comparison from a contraction.** Given a contraction of the total space of B, for every y there is an isomorphism from the wrapped paths starting at x and ending at y to B y, with forward function depEncode and return function depDecode.

**Proof.** In the direction starting with a wrapped path, the returned object wraps another proof of the same proposition. Unpack both layers and use proof irrelevance. In the direction starting with d, the composite transports b along the first projection of the path to ⟨y, d⟩. Apply Lemma 11.3 to exactly this path. The second argument distinguishes the chosen decoding map from an arbitrary assignment of candidate paths.
-/

theorem depComparison (B : A → Type v) (b : B x) (c : Contraction (Sigma B))
    (y : A) :
    ∃ e : Iso (depToken.{u,v} x y) (B y),
      e.go = depEncode B b y ∧ e.back = depDecode B b c y := by
  refine ⟨⟨depEncode B b y, depDecode B b c y, ?_, ?_⟩, rfl, rfl⟩
  · rintro ⟨⟨p⟩⟩
    exact congrArg (fun q : x = y => (⟨⟨q⟩⟩ : depToken.{u,v} x y))
      (Subsingleton.elim _ p)
  · intro d
    exact depProjected B ⟨x,b⟩ ⟨y,d⟩ (depRecenter B b c y d)

/-!
**Exercise 11.5 · The converse with less data.** Assume only that for each y and d in B y some wrapped path from x to y encodes to d. Prove that the total space of B has a contraction at ⟨x, b⟩. Where does the logical sort of the target matter?

**Solution.** Use the indicated pair as center. For a target ⟨y, d⟩ the goal is an equality, hence a proposition. Open the existential hypothesis at this goal to get a wrapped path with its computation. Unwrap it, then apply the dependent pair criterion with this path and the computation as the comparison over it. We extracted no function choosing witnesses from mere existence. In a higher theory the required equality itself might carry data, so merely knowing existence could be too weak.
-/

theorem depEnough (B : A → Type v) (b : B x)
    (hit : ∀ y (d : B y), ∃ p, depEncode B b y p = d) :
    ∃ c : Contraction (Sigma B), c.center = ⟨x,b⟩ := by
  refine ⟨⟨⟨x,b⟩, ?_⟩, rfl⟩
  rintro ⟨y,d⟩
  obtain ⟨p, h⟩ := hit y d
  exact (depPairCriterion B _ _).mpr ⟨p.down.down, h⟩

/-!
**Theorem 11.6 · The singleton criterion.** For a family B and distinguished b in B x, its total space admits a contraction exactly when, at every endpoint y, encoding from wrapped paths is the forward map of an isomorphism onto B y.

**Proof.** From a contraction take the isomorphisms of Theorem 11.4, forgetting the formula for their return maps. Conversely, for given y and d apply the return map of the supplied isomorphism to d. Its right inverse law shows that encoding this wrapped path gives d. Exercise 11.5 now supplies the contraction. The two existential statements are compared as propositions.
-/

theorem depCriterion (B : A → Type v) (b : B x) :
    Nonempty (Contraction (Sigma B)) ↔
    ∀ y, ∃ e : Iso (depToken.{u,v} x y) (B y), e.go = depEncode B b y := by
  constructor
  · rintro ⟨c⟩ y
    obtain ⟨e, h, _⟩ := depComparison B b c y
    exact ⟨e, h⟩
  · intro iso
    have hit (y : A) (d : B y) : ∃ p, depEncode B b y p = d := by
      obtain ⟨e, h⟩ := iso y
      exact ⟨e.back d, h ▸ e.right d⟩
    obtain ⟨c, _⟩ := depEnough B b hit
    exact ⟨c⟩

/-!
**Exercise 11.7 · A diagnostic using one fiber.** Suppose there exist two distinct comparisons at the same endpoint. Prove that no contraction of the total space exists in this native setting. Can one reuse the proof without proof irrelevance?

**Solution.** A contraction identifies the two pairs by passing through its center. Corollary 6.5 then identifies the second coordinates and gives the contradiction. That corollary discarded the base loop. With higher identities one must analyze what the base loop does to the second coordinate before attempting this argument.
-/

theorem depObstruction (B : A → Type v) (b d : B x) (h : b ≠ d) :
    ¬ Nonempty (Contraction (Sigma B)) := by
  rintro ⟨c⟩
  exact h ((depOneFiber B b d).mp (depRecenter B b c x d))

/-!
# 12. Induction from a distinguished witness

A comparison theorem has a second life as an induction rule. Suppose the total space of comparisons starting at x contracts to the preferred pair o. To construct a value for every endpoint and every comparison, it should suffice to give a value at o. The requested values may live in different types as the comparison varies. In the terminology of induction these types form the motive.

For example, take an endpoint to be a proposition Q and a comparison to be logical equivalence from a fixed proposition P to Q. The preferred comparison is reflexive equivalence at P. A rule that reduces all comparisons to this one would let us reason about logical equivalences much as we reason about equalities. At the end of the chapter we will attempt the same experiment with isomorphisms of arbitrary types.

## Extending one value

We phrase induction for a type T with point o. Later T will be a total space. Given a contraction c, travel from o back to the center and then out to t. Transport the seed value along this route. The whole construction uses paths in T, so it can depend on every coordinate of a pair.
-/

def depExtend {T : Type u} (o : T) (c : Contraction T)
    (P : T → Type v) (a : P o) (t : T) : P t :=
  move P ((c.reach o).symm.trans (c.reach t)) a

/-!
**Lemma 12.1 · Computation at the seed.** The extension of a along a contraction evaluates at o to a.

**Proof.** At o the route traverses a path backward and then forward. For a general path between arbitrary endpoints this composite equals reflexivity by induction on the path. Substitute this cancellation into the transport formula. Transport along reflexivity returns a. A computation proved by an equality is called a propositional computation rule.
-/

theorem depAtOrigin (o : A) (c : Contraction A) (P : A → Type v) (a : P o) :
    depExtend o c P a o = a := by
  have cancel {x y : A} (p : x = y) : p.symm.trans p = rfl := by
    cases p
    rfl
  exact congrArg (fun p : o = o => move P p a) (cancel (c.reach o))

/-!
**Lemma 12.2 · Recovering a section.** Given a section s of P, extending its value at o gives back s as a section.

**Proof.** Compare the two sections at t by function extensionality. The extension transports s at o along the chosen route. By the section law of Theorem 1.1 this is s at t, regardless of how the route was selected.
-/

theorem depRecoverSection (o : A) (c : Contraction A) (P : A → Type v)
    (s : (t : A) → P t) : depExtend o c P (s o) = s := by
  funext t
  exact sectionLaw P s ((c.reach o).symm.trans (c.reach t))

/-!
**Exercise 12.3 · Eliminating dependence on the contraction.** For two contractions c and d of the same type and the same seed data, show that their extensions are equal as sections. Use only the two preceding laws after naming the section produced by d.

**Solution.** Let s be the extension given by d. The computation rule identifies s at o with the seed. Map this equality in reverse through extension by c. It remains to compare the extension by c of s at o with s itself. The recovery law gives precisely that equality. The argument needs no comparison of the contraction records.
-/

theorem depIndependent (o : A) (c d : Contraction A)
    (P : A → Type v) (a : P o) :
    depExtend o c P a = depExtend o d P a := by
  exact (congrArg (depExtend o c P) (depAtOrigin o d P a).symm).trans
    (depRecoverSection o c P (depExtend o d P a))

/-!
## Testing an induction principle

An induction operation will take a motive P on T and a seed in P o and return a section of P. Fix the universe of motives separately from that of T. For the converse we need only the particular motive that records paths out of o. Even the computation law at the seed is unnecessary to force a contraction.
-/

def depInduction {T : Type u} (o : T) :=
  (P : T → Type v) → P o → (t : T) → P t

/-!
**Theorem 12.4 · Induction detects contraction.** For any o in T, the existence of an induction operation based at o for all motives of a fixed universe is equivalent to the existence of a contraction of T.

**Proof.** Apply the proposed induction operation to the family of wrapped paths from o, with the reflexive path at o as seed. Unwrapping the result at each t gives a path from o to t and hence a contraction. Conversely use extension along the given contraction for every motive and seed. Lemma 12.1 also gives its computation rule.
-/

theorem depDetect (o : A) :
    Nonempty (depInduction.{u,v} o) ↔ Nonempty (Contraction A) := by
  constructor
  · rintro ⟨ind⟩
    let paths := ind (depToken.{u,v} o) (depReflexive o)
    exact ⟨⟨o, fun t => (paths t).down.down⟩⟩
  · rintro ⟨c⟩
    exact ⟨depExtend o c⟩

/-!
**Corollary 12.5 · Induction for comparisons.** Take o to be the pair of x and b in the total space of B. Induction at o for all type-valued motives in the lowest universe is available exactly when the canonical encoding map from wrapped paths to comparisons at every y is the forward map of an isomorphism.

**Proof.** Apply Theorem 12.4 to this total space, then use the singleton criterion of Theorem 11.6 with the same x and b. Each intermediate proposition asserts the existence of a contraction of exactly the same type.
-/

theorem depCombinedRule (B : A → Type v) (b : B x) :
    Nonempty (depInduction.{max u v,0} (⟨x,b⟩ : Sigma B)) ↔
    ∀ y, ∃ e : Iso (depToken.{u,v} x y) (B y), e.go = depEncode B b y := by
  exact (depDetect _).trans (depCriterion B b)

/-!
## A positive and a negative experiment

For fixed proposition P use other propositions as endpoints. At Q store a lifted proof of logical equivalence between P and Q. Propositional extensionality supplies a path between the endpoints. Proof irrelevance controls the remaining comparison. The two ingredients play different roles.
-/

def depLogic (P Q : Prop) : Type := PLift (P ↔ Q)

def depLogicOrigin (P : Prop) : Sigma (depLogic P) :=
  ⟨P,⟨Iff.rfl⟩⟩

/-!
**Theorem 12.6 · Induction on logical equivalences.** The total space of propositions Q equipped with a lifted logical equivalence from a fixed P admits induction based at the reflexive comparison, for motives in any given universe.

**Proof.** By Theorem 12.4 it suffices to contract this total space. Choose the preferred pair as center. For a target with equivalence h use propositional extensionality on h to identify P with Q. In the remaining comparison over that path both entries are wrappers of proofs of the same proposition. Unpack the wrappers and use proof irrelevance. The pair criterion assembles the result.
-/

theorem depPropositional (P : Prop) :
    Nonempty (depInduction.{0,v} (depLogicOrigin P)) := by
  apply (depDetect _).mpr
  refine ⟨⟨depLogicOrigin P, ?_⟩⟩
  rintro ⟨Q, h⟩
  apply (depPairCriterion (depLogic P) _ _).mpr
  refine ⟨propext h.down, ?_⟩
  have thin (a b : depLogic P Q) : a = b := by
    cases a
    cases b
    rfl
  exact thin _ _

/-!
**Exercise 12.7 · Testing a false principle.** Replace P by Bool, the endpoints by small types, and a comparison by an isomorphism from Bool. Disprove induction based at the identity isomorphism by using a comparison at just one endpoint.

**Solution.** Use the endpoint Bool twice. The identity and negation are isomorphisms. If the records were equal, applying their forward maps to false would identify false with true. Thus this fiber contains distinct comparisons. Exercise 11.7 excludes a contraction of the total space and Theorem 12.4 excludes the induction operation. The arbitrary universe of all small types appears here only as the domain of a motive.
-/

theorem depBooleanFailure :
    let e : Iso Bool Bool := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    ¬ Nonempty (depInduction.{1,0} (⟨Bool,e⟩ : Sigma (Iso Bool))) := by
  intro e
  have twice (b : Bool) : (!(!b)) = b := by cases b <;> rfl
  let s : Iso Bool Bool := ⟨Bool.not,Bool.not,twice,twice⟩
  have distinct : e ≠ s := by
    intro h
    have fail : false = true := congrArg (fun i => i.go false) h
    cases fail
  intro ind
  exact depObstruction (Iso Bool) e s distinct ((depDetect _).mp ind)

/-!
The negative experiment is the first one with the logical roles reversed. Instead of trying to produce a forbidden equality by univalence, we tested a proposed induction rule with a specially chosen motive. The proof pinpoints the assumption responsible for the obstruction. In applying Exercise 11.7 we treated the base loop as disposable. To understand a universe in which a loop itself can act as the swap, we must leave that assumption behind.
-/

/-!
# 13. What does univalence assert?

There is a difference between finding two presentations of the same two-element set and specifying which element of the first corresponds to which element of the second. The difference persists even when the two presentations literally coincide. We now change our mathematical setting so that an identification can record the correspondence. We will say explicitly when we return to the ordinary equality of Lean.

## Reading an identity type

Work for a moment in intensional dependent type theory. Write Id A x y for the type of paths from x to y in A, and write 1x for the reflexive path. There is no general rule here identifying every two members of Id A x y. In particular, the comparison of two such members p and q takes place in another type, Id (Id A x y) p q. A member of that type is a path between paths. This construction can be iterated.

The rule J, or based path induction, says the following. Fix x. Suppose D assigns a type D y p to every endpoint y and path p from x to y. From a term d of D x 1x one obtains a term of D y p for every y and p, computing to d in the reflexive case. To construct inverses, take D y p to be Id A y x. To compose a path p from x to y with q from y to z, induct on q with target Id A x z, using p in the reflexive case. Write p · q in the order of travel. We use ap f p for the action of f on a path, obtained by the same rule with reflexive output.

Try to set D y p equal to the assertion that p and 1x are equal. For a variable y these two proposed endpoints of the assertion have different types. Thus this attempted use of J fails before we even reach the reflexive case. A type with only reflexivity as a constructor can support rich path spaces. The generalization required by the elimination rule matters.

Every cancellation used below has a short derivation. For p · 1 use computation, for 1 · p use induction on p. Both inverse laws follow by induction on the single path with its other endpoint free. For associativity of p · q · r induct on r. Both sides then reduce to p · q. Applying a function to a composite respects composition by induction on the second path. These are paths between expressions. Different ways of proving them may themselves invite comparison.

## From a universe to a map

Take a universe U of codes with a decoding family El. Writing A for both a code and its decoding is convenient when the intended meaning is clear. A path p from A to B yields a function El A → El B by transport. Its fiber at b is the dependent sum of pairs consisting of a in El A and a path from its transported value to b. This second component is data. Replacing the sum with an existential proposition would change the question.

For a type T, write isContr T for the type of pairs of a point c and a path from c to each t in T. For a map f, write isEquiv f for the dependent product, over target points b, of isContr of the fiber of f at b. Finally A ≃ B denotes the type of pairs of a function and a term witnessing isEquiv for that function. Even in the absence of univalence the identity function is an equivalence. Its fiber over b has center the pair of b and 1b. To reach a pair of a and p from a to b, induct on p with b free. The required path becomes reflexivity of the center. This also works with b fixed by using inverse paths and the inverse laws.

By J a path of codes gives an equivalence. In the reflexive case take the identity equivalence just constructed. Call this map idtoeqv. Its underlying function agrees with transport by J. The univalence axiom for U supplies, for every A and B in U, a term of isEquiv for this particular map.

**The comparison.** Id U A B → (El A ≃ El B), with p sent to idtoeqv p.

It is important that the arrow has already been defined. A promise that the two types have equally many components would leave open the question of which equivalence a particular path induces. Univalence supplies a center over each equivalence e. Its first coordinate is written ua e. Its second coordinate gives the computation path idtoeqv (ua e) = e. Nothing in this formulation asks a type checker to reduce the left side by a definitional equation.

## A place to store a witness

In the following Lean development P and E are types of presented paths and presented equivalences for a fixed pair of endpoints. They can be quite arbitrary. A relation R with values in Type records how two outputs are compared. The notation UaFiber retains a witness in R. These calculations verify particular operations on data. They do not assume that every such relation satisfies J, or construct a universe of higher types.
-/

universe uf ug uh ui

def UaFiber {P : Type uf} {E : Type ug} (f : P → E)
    (R : E → E → Type uh) (e : E) :=
  Σ p, R (f p) e

/-!
**Example 13.1 · Two reports of one outcome.** Even with only one possible input and one possible output, there can be two distinct members of the displayed fiber if a comparison carries a Boolean label.

**Proof.** Use the same input and respectively the labels false and true. Projecting any equality of the pairs onto the labels would equate the two Boolean constructors. The projection here is legitimate because the second type is constant.
-/

theorem uaTwoReports :
    ∃ a b : UaFiber (id : Unit → Unit) (fun _ _ => Bool) (),
      a.1 = b.1 ∧ a ≠ b := by
  refine ⟨⟨(), false⟩, ⟨(), true⟩, rfl, ?_⟩
  intro h
  have bad : false = true :=
    congrArg (fun t : Sigma (fun _ : Unit => Bool) => t.2) h
  cases bad

/-!
**Exercise 13.2 · What would make projection safe?** If every comparison R s t is a subsingleton in Lean, prove that equality of the first coordinates suffices for equality in the displayed fiber.

**Solution.** Expose the two dependent pairs and identify their indices first. The witnesses now belong to a single type. Use subsingleton elimination in that type and rebuild the equality with the common index fixed.
-/

theorem uaThinProjection {P : Type uf} {E : Type ug}
    {f : P → E} {R : E → E → Type uh} {e : E}
    (thin : ∀ s t, Subsingleton (R s t)) (a b : UaFiber f R e)
    (h : a.1 = b.1) : a = b := by
  obtain ⟨p,r⟩ := a
  obtain ⟨q,s⟩ := b
  change p = q at h
  cases h
  have k := (thin (f p) e).elim r s
  cases k
  rfl

/-!
The example does not supply a counterexample to any law of paths. An arbitrary comparison with two labels has yet to earn the right to be interpreted as a path space. Its purpose is to locate exactly which field was discarded in the proof about subtypes in Chapter 5.
-/

def uaChangeReport {P : Type uf} {E : Type ug}
    {f : P → E} {R S : E → E → Type uh} {e : E}
    (k : ∀ a b, R a b → S a b) (t : UaFiber f R e) : UaFiber f S e :=
  ⟨t.1, k _ _ t.2⟩

/-!
**Exercise 13.3 · A map between fibers.** Given a way of converting any report in R to one in S at the same endpoints, construct a map of the two fibers over e preserving the input. Prove that the identity conversion gives the identity on the fiber.

**Solution.** Pair the old first component with the converted second component. For the identity conversion, decompose a pair and compute both projections. We package the construction for all conversions at once so the identity condition refers to the very same operation.
-/

theorem uaKeepInput {P : Type uf} {E : Type ug}
    {f : P → E} {R S : E → E → Type uh} {e : E}
    (k : ∀ a b, R a b → S a b) (t : UaFiber f R e) :
    (uaChangeReport k t).1 = t.1 ∧
      uaChangeReport (R := R) (S := R) (fun _ _ => id) t = t := by
  cases t
  exact ⟨rfl, rfl⟩

/-!
# 14. The center over an equivalence

Imagine receiving a procedure that prints a path for every equivalence. How would you test it? First apply the comparison to its output. You should recover the input equivalence. Next give the procedure the comparison of a path you already know. You should recover that path, including any loop information that it carries. These two tests are the beta and eta laws. They come from different parts of the same contraction.

## Reading a contraction twice

In type theory fix A and B and abbreviate idtoeqv to f. The fiber of f over e has center ⟨ua e, β e⟩. Thus β e goes from f (ua e) to e. For p from A to B, take the fiber over f p. It contains the conspicuous point ⟨p, reflexivity⟩. The contraction gives a path from its center to this point. Applying the first projection gives η p from ua (f p) to p. The second projection has a more delicate meaning, which we will recover in Chapter 15.

Here is a general way to extract both laws in Lean without collapsing all comparisons into propositions. Supply a comparison D on inputs, R on outputs, and H on points of the same fiber. A path of pairs must project to a path of inputs, which we record as a field. The interface specifies no composition of paths. Its generality is useful for identifying how much of the argument only needs projection. We use Nonempty when making a proposition about the existence of a witness. The definitions of beta and eta return the witnesses themselves.
-/

variable {P : Type uf} {E : Type ug} {f : P → E}
  {D : P → P → Type uh} {R : E → E → Type ui}

structure UaChart (f : P → E) (D : P → P → Type uh)
    (R : E → E → Type ui) where
  refl : ∀ e, R e e
  H : ∀ e, UaFiber f R e → UaFiber f R e → Type (max uh ui)
  fst : ∀ e a b, H e a b → D a.1 b.1
  center : ∀ e, UaFiber f R e
  reach : ∀ e b, H e (center e) b

def uaRead (c : UaChart f D R) (e : E) : P := (c.center e).1

def uaBeta (c : UaChart f D R) (e : E) : R (f (uaRead c e)) e :=
  (c.center e).2

def uaEta (c : UaChart f D R) (p : P) : D (uaRead c (f p)) p :=
  c.fst (f p) _ _ (c.reach (f p) ⟨p, c.refl (f p)⟩)

/-!
**Theorem 14.1 · Uniqueness against a given comparison.** In a chart over f, suppose p is any input and r compares f p to e. There is a D-comparison from the selected input over e to p. In particular the choice is independent up to D of the procedure that produced p.

**Proof.** Regard p together with r as a single point in the fiber over e. Travel to it from the center and apply the supplied projection. The special case of reflexive r is the construction of eta above.
-/

theorem uaAgainst (c : UaChart f D R) (p : P) (e : E)
    (r : R (f p) e) : Nonempty (D (uaRead c e) p) := by
  exact ⟨c.fst e _ _ (c.reach e ⟨p,r⟩)⟩

/-!
**Corollary 14.2 · Comparing two choices of centers.** Two charts over the same data f, D and R select D-related inputs over every e, even if they use different notions of comparison inside their fibers.

**Proof.** Take the second selection as the competing input for the first chart. Its beta witness is precisely the comparison needed to enter the fiber of the first chart.
-/

theorem uaTwoChoices (c d : UaChart f D R) (e : E) :
    Nonempty (D (uaRead c e) (uaRead d e)) := by
  exact uaAgainst c _ _ (uaBeta d e)

/-!
## A chart one can inspect

To see the interface filled in, turn an ordinary equality into data by storing its proof in PLift. For an isomorphism of Lean types let comparisons at both ends be lifted equalities. We can take equality of whole fiber points for H, lifted to the appropriate universe. In this case proof irrelevance is available inside the reports. An arbitrary comparison would require more work.
-/

def uaDiscrete (e : Iso U V) :
    UaChart e.go (fun x y => PLift (x = y)) (fun a b => PLift (a = b)) where
  refl _ := ⟨rfl⟩
  H _ a b := PLift (a = b)
  fst _ _ _ h := ⟨congrArg Sigma.fst h.down⟩
  center v := ⟨e.back v, ⟨e.right v⟩⟩
  reach v b := by
    refine ⟨?_⟩
    apply uaThinProjection (f := e.go) (R := fun a b => PLift (a = b))
    · intro a b
      exact ⟨by rintro ⟨h⟩ ⟨k⟩; rfl⟩
    · exact (congrArg e.back b.2.down.symm).trans (e.left b.1)
/-!
**Example 14.3 · Reading a discrete chart.** When the forward map is an isomorphism between Lean types and comparisons are lifted equalities, the displayed chart selects its given inverse function.

**Proof.** The center over v has first coordinate the inverse image of v. The computation is definitional because we specified the center, even though its uniqueness needs the inverse laws.
-/

theorem uaDiscreteValue (e : Iso U V) : uaRead (uaDiscrete e) = e.back := by
  rfl

/-!
**Exercise 14.4 · A section without uniqueness.** Find a map of Lean types with a chosen preimage for each output but no inverse that returns every input after applying the map.

**Solution.** Forget a Boolean, retaining the unique point of Unit. Always choose false. Any function recovering every input must return both false and true at this one point. This example has the first test and fails the second, so producing paths with a computation rule alone would leave an essential question unanswered.
-/

theorem uaSectionOnly :
    ∃ k : Bool → Unit, (∃ s : Unit → Bool, ∀ y, k (s y) = y) ∧
      ¬ ∃ t : Unit → Bool, ∀ x, t (k x) = x := by
  refine ⟨fun _ => (), ⟨fun _ => false, fun _ => rfl⟩, ?_⟩
  rintro ⟨t,h⟩
  have bad : false = true := (h false).symm.trans (h true)
  cases bad

/-!
**Exercise 14.5 · Detecting an extra loop.** For a chart with D-comparisons implying ordinary equality, prove that the comparison map reflects equality. Derive this even if R has many reports between two outputs.

**Solution.** Given f p equal to f q, rewrite the selected input over f p as the selected input over f q. Eta identifies the two ends of this short chain with p and q. No comparison of R-witnesses is needed.
-/

theorem uaDetect (c : UaChart f D R) (sep : ∀ a b, D a b → a = b)
    {p q : P} (h : f p = f q) : p = q := by
  calc
    p = uaRead c (f p) := (sep _ _ (uaEta c p)).symm
    _ = uaRead c (f q) := congrArg (uaRead c) h
    _ = q := sep _ _ (uaEta c q)

/-!
# 15. The triangle hidden in a fiber

The center of a fiber carries a proof that it lies over the correct output. A path from the center to another point of the fiber must respect that proof. A useful coherence law is hidden here. Recovering it will also explain why we were so careful with the definition of equivalence.

## Transport with one moving endpoint

In intensional type theory fix f from P to E and e in E. In the family sending p to paths from f p to e, transport along h from p to q sends a path r to the inverse of ap f h followed by r. Prove the formula by induction on h. Transport then computes to the identity, and prefixing r with a reflexive path gives r by the left unit law. With the other endpoint moving instead, the path is appended on the right. The location of the inverse follows from the endpoints.

Apply this calculation to a path in the fiber from ⟨p,r⟩ to ⟨q,s⟩ with first projection h. The dependent second projection says that the transported r equals s. To obtain that projection, apply J to the path of pairs itself. In the reflexive case it is simply reflexivity of r. Cancelling the inverse in the formula gives the triangle

**Fiber triangle.** ap f h · s = r.

For the special path used to produce η p, the source has report β (f p) and the target has report reflexivity. Removing the right unit yields ap f (η p) = β (f p). This equation compares paths between outputs. It is the additional law of a half-adjoint equivalence in one common orientation. Two arbitrary homotopies witnessing inverse laws need not satisfy it for the chosen witnesses.

## Calculating with reports

In Lean, implement the triangle when reports compose by a specified operation. A coherent projection sends a path between two reported inputs to a comparison of inputs. Applying f to this comparison and composing with the target report must recover the source report. This is one layer of the preceding calculation, recorded as a hypothesis on the interface. We can now test exactly how one gets the special triangle.
-/

structure UaTriangle (c : UaChart f D R) where
  seq : ∀ {a b d}, R a b → R b d → R a d
  right : ∀ {a b} (r : R a b), seq r (c.refl b) = r
  act : ∀ {p q}, D p q → R (f p) (f q)
  face : ∀ e a b (h : c.H e a b),
    seq (act (c.fst e a b h)) b.2 = a.2

/-!
**Theorem 15.1 · The special triangle.** For a chart with the stated coherence, the action of f on eta at p is the beta report over f p.

**Proof.** Use the face law on the path from the center to the point whose first component is p and whose report is reflexive. At the source the report is beta. On the target side remove the reflexive factor by the right unit law.
-/

theorem uaTriangleAt (c : UaChart f D R) (t : UaTriangle c) (p : P) :
    t.act (uaEta c p) = uaBeta c (f p) := by
  have h := t.face (f p) _ _ (c.reach (f p) ⟨p, c.refl (f p)⟩)
  exact (t.right (t.act (uaEta c p))).symm.trans h

/-!
**Exercise 15.2 · Test the orientation.** At fixed endpoints let reports form a group written additively, with the action on comparisons the identity. For incoming report r and outgoing report s, solve the face equation for the comparison h in the integer case. Does reversing the path of pairs change the sign?

**Solution.** The face equation reads h + s = r. Subtract s to obtain r minus s, and reversing source and target gives s minus r. These integers are negatives. Solving instead for a path from the second report to the first would reverse the sign.
-/

theorem uaIntegerFace (h r s : Int) :
    (h + s = r ↔ h = r - s) ∧ s - r = -(r - s) := by
  omega

/-!
## Improving a poor choice

A quasi-inverse of f consists of g and paths α x from g (f x) to x and ε y from f (g y) to y. To see why a quasi-inverse suffices to establish equivalence, it helps to repair the triangle explicitly. Keep α and replace ε y by the composite below. We abbreviate composition of functions by juxtaposition and write inv for path reversal.

**Correction.** ε′ y = inv (ε (fg y)) · ap f (α (g y)) · ε y.

Trace the types. The reversed path starts at fg y and reaches fgfg y. The middle path reaches fg y, after which ε y reaches y. The aim is ε′ (f x) = ap f (α x). This is a calculation in intensional type theory. We include it so that an application of the inverse criterion need never depend on proof irrelevance.

For any homotopy k from u to v and path p from a to b, its naturality square is ap u p · k b = k a · ap v p. Induct on p to reduce both sides to k a by the unit laws. Take k to be α and p to be α x. After cancelling the common last path we get ap (gf) (α x) = α (gf x). Applying f and using functoriality of ap identifies the middle path in ε′ (f x) with ap (fg) (ap f (α x)). Functoriality for a composite of functions follows by J on the path. Now use naturality of ε at ap f (α x). The last two factors become ε (fgf x) · ap f (α x). The first two factors cancel, giving the desired triangle.

Over an arbitrary y take center ⟨g y, ε′ y⟩. To reach ⟨x,p⟩ induct on p with y varying. At y equal to f x choose α x as the first path. The fiber triangle is exactly the corrected law after adjoining a right unit. It constructs the required second path by the transport calculation above. A base path and such a second path give a path of pairs by induction on the base path followed by the action of pairing on the second path. This proves contractibility of every fiber. In particular, in subsequent arguments two-sided inverse laws suffice even when their proofs carry information.

**Exercise 15.3 · A local repair.** In the integer calculation let a and b be reports for the same loop. Replace b by the composite of its inverse, a, and b. Show both that the correction returns a and that it leaves b unchanged precisely when the original triangle held.

**Solution.** Addition of integers is commutative, so opposite contributions from b cancel. Substitution of a for the corrected value leaves the condition a equals b. The calculation demonstrates a repair in an abelian example. In the preceding general argument, naturality supplied a square where commuting summands would have been unjustified.
-/

theorem uaRepair (a b : Int) :
    -b + a + b = a ∧ (-b + a + b = b ↔ a = b) := by
  omega

/-!
**Exercise 15.4 · One missing hypothesis.** Give two integer reports over the same input for which the special triangle fails when the action is the identity. Can the mere existence of both reports force their coherence?

**Solution.** Choose zero for the report called eta and one for the report called beta. The identity action leaves zero fixed. The inequality prevents this choice from arising from a compatible face law. Both reports can exist while the law on this particular pair fails.
-/

theorem uaIncompatible : ∃ a b : Int, id a ≠ b := by
  exact ⟨0, 1, by decide⟩

/-!
# 16. Induction on an equivalence

A proof involving an arbitrary isomorphism often starts by choosing coordinates and ends by undoing that choice. Univalence provides a way to change coordinates inside a proof. The price is a constraint on the statement to be proved. Its target must make sense as the object and its comparison with the starting object vary together.

## The eliminator

In intensional type theory fix A in a univalent universe. Suppose C assigns a type C B e to each B and each equivalence e from A to B. We are given d in C A id. For a path p from A to B use J to obtain a term j B p of C B (idtoeqv p), taking d in the reflexive case. Given e, take p to be ua e. Transport j B p along β e in the family C B. This is the desired element of C B e.

Does the construction compute to d on the identity? At the identity take η of reflexivity, a path h from ua id to reflexivity. The dependent action of j on h says that transport of j A (ua id) in the composite family agrees with j A reflexivity. Transport in a composite family agrees with transport along the image path by induction on h. Chapter 15 identifies that image with β id. Thus the value obtained above equals d by a path. This use of the triangle explains the benefit of a specified contraction over every equivalence.

Here is a frequent mistake. One tries to prove that every automorphism fixes a chosen point by induction on the automorphism. A fixed point of A cannot be compared with its image in a variable B until a corresponding point of B has been specified. Including an arbitrary point of B in the data leaves it arbitrary even in the identity case. Taking the corresponding point to be the image makes the desired assertion tautological. Neither route proves that every automorphism of A fixes the original point.

## Computing with a change of index

In the Lean interface a family C over E can be evaluated after reading a code in P. An action along R transports its values between output indices. The operation below uses beta exactly once. An actual induction on paths, when available, would be used first to supply j.
-/

def uaExtend (c : UaChart f D R) (C : E → Type v)
    (act : ∀ a b, R a b → C a → C b)
    (j : ∀ p, C (f p)) (e : E) : C e :=
  act _ _ (uaBeta c e) (j (uaRead c e))

/-!
**Figure 16 · Reading a comparison.** An input report h has endpoints p and q. Its image compares f p with f q. The action on the bottom edge is the one that acts on the motive.

**Theorem 16.1 · Computation on presented paths.** Suppose j respects each D-comparison by transport along its image under the action in a coherent triangle. Then extending j and evaluating at f p recovers j p.

**Proof.** The extension transports along beta at f p. Substitute the special triangle, replacing that report by the image of eta. Compatibility of j with this very comparison completes the calculation.
-/

theorem uaExtensionLaw (c : UaChart f D R) (t : UaTriangle c)
    (C : E → Type v) (act : ∀ a b, R a b → C a → C b)
    (j : ∀ p, C (f p))
    (law : ∀ a b (h : D a b), act _ _ (t.act h) (j a) = j b)
    (p : P) : uaExtend c C act j (f p) = j p := by
  unfold uaExtend
  rw [← uaTriangleAt c t p]
  exact law _ _ (uaEta c p)

/-!
**Proposition 16.2 · Uniqueness among compatible extensions.** Let s be a section of C respecting the action of every output report. If s agrees with j at every f p, then s is the extension above.

**Proof.** At e, apply compatibility of s to the beta comparison from the output of the selected input to e. Its starting value agrees with j there. Function extensionality combines the resulting pointwise equalities.
-/

theorem uaUniqueExtension (c : UaChart f D R) (C : E → Type v)
    (act : ∀ a b, R a b → C a → C b)
    (j : ∀ p, C (f p)) (s : ∀ e, C e)
    (nat : ∀ a b (r : R a b), act a b r (s a) = s b)
    (onPath : ∀ p, s (f p) = j p) :
    s = uaExtend c C act j := by
  funext e
  unfold uaExtend
  rw [← onPath]
  exact (nat _ _ (uaBeta c e)).symm

/-!
**Exercise 16.3 · The logical version.** If a predicate L on E is preserved by output reports, prove that L holds everywhere precisely when it holds on every f p. How much of the triangle calculation is needed?

**Solution.** Restricting a universal statement is immediate. In the reverse direction apply the given statement to the selected input over e and use its beta report to reach e. There is no computation law to check, and the proof needs no triangle.
-/

theorem uaLogical (c : UaChart f D R) (L : E → Prop)
    (step : ∀ a b, R a b → L a → L b) :
    (∀ e, L e) ↔ ∀ p, L (f p) := by
  constructor
  · exact fun h p => h (f p)
  · exact fun h e => step _ _ (uaBeta c e) (h (uaRead c e))

/-!
**Exercise 16.4 · Detecting a false generalization.** Show that a property of Boolean automorphisms can hold at the identity yet fail at another automorphism. Choose a property whose failure is visible at a single point.

**Solution.** Test whether the forward function fixes false. The identity passes. The interchange fails because it sends false to true. The expression testing equality to false at the target assumes the target is already Bool. This pinpoints the missing variation of endpoint.
-/

theorem uaFixedTarget :
    ∃ L : Iso Bool Bool → Prop,
      (∀ e, e.go = id → L e) ∧ ∃ e, ¬ L e := by
  have inv (b : Bool) : (!(!b)) = b := by cases b <;> rfl
  refine ⟨fun e => e.go false = false, ?_,
    ⟨⟨Bool.not, Bool.not, inv, inv⟩, ?_⟩⟩
  · intro e h
    exact congrFun h false
  · intro h
    cases h

/-!
## The total space revisited

There is a geometric restatement. Over each B put the type of equivalences from A to B. The total space has the distinguished point ⟨A,id⟩. Take C B e to be the type of paths from that point to ⟨B,e⟩. Reflexivity supplies the base case, so equivalence induction contracts the total space. In particular all choices of presentation equipped with the actual equivalence are connected in a specified way.

Forgetting the equivalence changes the picture. One may still know, in the sense of a truncated existence assertion, that B is equivalent to A. Now a loop can act by a nonidentity automorphism of A. Retaining an explicit comparison rigidifies a presentation. The distinction will return when the origin of a clock is forgotten and later when a torsor has no chosen point.

# 17. Why functions are determined pointwise

A function which projects out of a contractible fiber looks harmless. What happens to a whole family of such projections when one must give a section simultaneously over every point of the base? The answer is a route from univalence to function extensionality. This is a dependency question. Lean already supplies function extensionality, so a proof using funext in Lean cannot by itself answer it.

## Weak function extensionality

In this section we reason in intensional type theory with univalence for a universe closed under the small sums and products in use. Assume judgmental eta for dependent functions and dependent pairs. Thus reassembling a pair from its two projections or a function from its evaluations gives back the original term by conversion. Weak function extensionality says that a dependent product of contractible types is contractible. We derive it without identifying functions merely because they agree pointwise.

First, postcomposition with an equivalence e from X to Y gives an equivalence from functions Z → X to functions Z → Y. By Chapter 16 we may vary Y and e together. At the identity this map is the identity by function eta. Its fibers contract by Chapter 13. This argument uses univalence precisely at the induction on e.

Let B be a family of contractible types over A. The projection π from the total space T of B to A is an equivalence. Its fiber at a is equivalent to B a by transporting the stored second coordinate along the path to a. The reverse sends b to the pair ⟨a,b⟩ with reflexive report. One composite computes immediately and the other follows by J on the report. Equivalence preserves a contraction by taking the image of the center and composing the image of its contracting paths with the inverse law. Thus every fiber of π contracts.

Postcompose functions out of A with π. The fiber over the identity function consists of pairs of g from A to T and a path from π after g to the identity. It is contractible by the first paragraph. The desired product of the B a is a retract of this fiber. Send a section s to the function a ↦ ⟨a,s a⟩ with reflexive report. To return, evaluate the given function path at a, then transport the second component of g a along that path to land in B a. On an inserted section evaluation of reflexivity is reflexivity. Transport computes and function eta recovers s. A retract of a contractible type contracts by the same center argument, using only one inverse law.

**Lemma 17.1 · One inverse law suffices.** Let i send U into V and let r return from V to U with r after i the identity pointwise. A contraction of V supplies a contraction of U with center the image under r of the old center.

**Proof.** To reach x, go in V from the center to i x, apply r to the path and append the specified return path at x. The proof is parametric in the contraction and uses no extensionality.
-/

theorem uaRetract (i : U → V) (r : V → U) (ret : ∀ x, r (i x) = x)
    (c : Contraction V) :
    ∃ d : Contraction U, d.center = r c.center := by
  exact ⟨⟨r c.center, fun x => (congrArg r (c.reach (i x))).trans (ret x)⟩,
    rfl⟩

/-!
For a formal calculation of the two maps, let UaSplitting B consist of the functions to the total space equipped with the required equality of functions. Evaluation uses congrFun, which acts on an already given path of functions. It makes no inference from pointwise equality to equality of functions.
-/

def UaSplitting (B : A → Type v) :=
  {g : A → Sigma B // (fun x => (g x).1) = id}

def uaInsert (B : A → Type v) (s : ∀ a, B a) : UaSplitting B :=
  ⟨fun a => ⟨a,s a⟩, rfl⟩

def uaExtract (B : A → Type v) (t : UaSplitting B) (a : A) : B a :=
  move B (congrFun t.property a) (t.val a).2

/-!
**Theorem 17.2 · The return calculation.** Extracting a section from its inserted splitting returns the given section.

**Proof.** The equation of functions supplied at insertion is reflexive. Its evaluation at every argument is reflexivity, so the defining term reduces to the eta expansion of the original section.
-/

theorem uaReturnSection (B : A → Type v) (s : ∀ a, B a) :
    uaExtract B (uaInsert B s) = s := by
  rfl

/-!
**Exercise 17.3 · The weak conclusion.** Starting from an actual contraction of the type of splittings, obtain a contraction of the section type without invoking function extensionality.

**Solution.** Apply the retract calculation to the two maps just defined. The previous theorem gives the needed inverse law. In the result Nonempty records existence since the preceding lemma has packaged the center and its property in an existential statement.
-/

theorem uaWeakConclusion (B : A → Type v) (c : Contraction (UaSplitting B)) :
    Nonempty (Contraction (∀ a, B a)) := by
  obtain ⟨d,_⟩ := uaRetract (uaInsert B) (uaExtract B) (uaReturnSection B) c
  exact ⟨d⟩

/-!
## From weak to full

For a fixed dependent function s, form the family H t of pointwise paths from s to t. We want the canonical map happly from paths s = t to H t to be an equivalence. The total space of H is equivalent to the product, over a, of pairs of a point b in B a and a path from s a to b. Send ⟨t,h⟩ to a ↦ ⟨t a,h a⟩ and split the paired outputs for the reverse. Function and pair eta give the two composites, with pair induction on the outer pair if needed. Each factor is contractible by J. Weak function extensionality and preservation of contractions give a contraction of the total space.

Here are the details of the final step, useful whenever an identity system appears. For any family H over X with r in H s, assume its total space contracts. Recenter at z = ⟨s,r⟩ by travelling back to the old center and then out again. The new path to z itself equals reflexivity by cancellation. Let encode send p from s to t to transport of r along p. For h in H t let decode take the first projection of the new path to ⟨t,h⟩. The dependent second projection says encode of decode equals h. To see decode of encode equals p, induct on p. It remains to project the new path to z itself, which we already identified with reflexivity. Chapter 15 converts these two homotopies to contractible fibers. For H t the pointwise paths, take r the pointwise reflexive family. Encode agrees with happly by path induction, proving full function extensionality.

**Exercise 17.4 · Splitting paired outputs.** In Lean let two sections vary together as a pair of functions. Give the corresponding function to pointwise pairs and its inverse, with both inverse laws.

**Solution.** At each input evaluate both sections and pair their outputs. In reverse project the two components pointwise. The return laws reduce to eta for products and functions. This nondependent product of outputs isolates the regrouping step above.
-/

theorem uaPairOutputs (B C : A → Type u) :
    ∃ e : Iso ((∀ a, B a) × (∀ a, C a)) (∀ a, B a × C a),
      ∀ s t a, e.go (s,t) a = (s a,t a) := by
  refine ⟨⟨fun p a => (p.1 a, p.2 a),
    fun h => (fun a => (h a).1, fun a => (h a).2), ?_, ?_⟩,
    fun _ _ _ => rfl⟩
  · intro p
    rfl
  · intro h
    rfl

/-!
# 18. The symmetries of a uniform choice

Someone hands you a sealed box with exactly two ports. Interchanging the ports gives a machine that works exactly as before. A specification says to mark one port using just the information given. Is there a rule whose result survives every change of presentation? If the two ports are numbered there is a very easy rule. The issue is whether numbering belongs to the data.

## A loop acts on a section

Let 2 be a type with two points 0 and 1 in a univalent universe. Its interchange σ is an equivalence by two applications of Boolean elimination and Chapter 15. The path ua σ is distinct from reflexivity. If it were reflexivity, applying idtoeqv and then evaluating the underlying map at 0 would, by beta, give a path from 1 to 0. To see directly why that cannot happen, construct a family over 2 taking the unit type at 1 and the empty type at 0. Transport of the unit point along that alleged path would inhabit the empty type.

Thus the universe containing 2 fails to be a set in the homotopy-theoretic sense. A set here is a type in which every two paths with the same endpoints are equal. The argument does not say that 2 itself fails to be a set. The two competing paths live one universe level of description higher, at the code for 2.

If a dependent section chooses a point at every code of a family, the section law of Chapter 1 forces that choice to be fixed by the transport of every loop. This calculation only uses J, so applies also in intensional type theory. Apply it to the component of 2, whose members are types X equipped with a mere assertion of equivalence to 2. Here mere means a proposition, and we assume propositional truncation. The swap loop lifts to this component. Indeed transport the mere assertion along the loop and identify it with the original assertion by propositionality. The pair path construction finishes the lift. The selected point would be fixed by the swap, which is impossible at either point.

A frequent response is to store the witnessing equivalence to 2 as part of the code. This changes the question. Its inverse sends 0 to a selected point, and a loop must now respect the chosen labeling. To isolate this difference, consider an ordinary Lean type with an arbitrary supplied isomorphism to Bool.
-/

def uaSwap : Iso Bool Bool :=
  ⟨Bool.not, Bool.not, by intro b; cases b <;> rfl,
    by intro b; cases b <;> rfl⟩

variable {B₀ : Type}

def uaToggle (e : Iso B₀ Bool) : B₀ → B₀ :=
  fun x => e.back (!(e.go x))

/-!
**Lemma 18.1 · No point survives.** For any labeling e of B₀ by the Booleans, the induced toggle on B₀ has no fixed point.

**Proof.** A fixed point would have a label equal to its own negation, since encoding after decoding cancels. Testing the two possible labels gives a contradiction.
-/

theorem uaNoFixed (e : Iso B₀ Bool) (x : B₀) : uaToggle e x ≠ x := by
  intro h
  have k := congrArg e.go h
  unfold uaToggle at k
  rw [e.right] at k
  cases he : e.go x <;> rw [he] at k <;> cases k

/-!
-/

def uaReverseLabels (e : Iso B₀ Bool) : Iso B₀ Bool where
  go x := !(e.go x)
  back b := e.back (!b)
  left x := by rw [Bool.not_not, e.left]
  right b := by rw [e.right, Bool.not_not]

/-!
**Theorem 18.2 · Labeling independence is impossible.** A rule selecting a point of B₀ from each Boolean labeling cannot be both insensitive to the choice of labeling and equivariant under reversing the two labels, provided at least one labeling exists.

**Proof.** Start with any labeling e. Reverse it by negating the outgoing label and negating the incoming label before decoding. The two inverse laws follow from cancelling e and cancelling double negation. Insensitivity says the two choices agree. Equivariance says the second is the toggle of the first. This yields a fixed point.
-/

theorem uaNoChoice (e : Iso B₀ Bool) (s : Iso B₀ Bool → B₀)
    (indep : ∀ a b, s a = s b)
    (equiv : ∀ a, s (uaReverseLabels a) = uaToggle a (s a)) : False := by
  exact uaNoFixed e (s e) ((equiv e).symm.trans (indep _ _))

/-!
**Exercise 18.3 · A rule that does use the labels.** Select the point labeled false. Check the reversal equation and exhibit failure of independence.

**Solution.** With reversed labels the selected point is the old point labeled true. Toggling the old selected point gives the same result by the right inverse law. Equality with the old selected point is therefore forbidden by Lemma 18.1.
-/

theorem uaLabelledChoice (e : Iso B₀ Bool) :
    (uaReverseLabels e).back false = uaToggle e (e.back false) ∧
    (uaReverseLabels e).back false ≠ e.back false := by
  have h : (uaReverseLabels e).back false = uaToggle e (e.back false) := by
    unfold uaToggle
    rw [e.right]
    rfl
  exact ⟨h, h.symm ▸ uaNoFixed e (e.back false)⟩

/-!
## A positive classification

What if the requested choice is a function on the ports? If a family selects an endomorphism of each type, naturality around a loop with transport e requires the selected function to commute with e. To derive this equation in type theory, take the dependent action of the section on the loop. Transport of an endomorphism along p acts by first transporting its argument backwards and then its value forwards. This formula holds by J with variable endpoint, using function eta at reflexivity. Evaluate the resulting equality at the forward image of an arbitrary argument and cancel the inverse pair. On two ports this restriction already classifies all possibilities.

**Proposition 18.4 · The centralizer on two points.** An endomorphism of Bool commutes with negation exactly when it is the identity or negation.

**Proof.** The commutation equation at false determines the value at true. If false maps to false we obtain the identity, and otherwise negation. Verify the converse by substitution. No assumption of invertibility was placed on the endomorphism.
-/

theorem uaCentralizer (g : Bool → Bool) :
    (∀ b, g (!b) = !(g b)) ↔ g = id ∨ g = Bool.not := by
  constructor
  · intro h
    have k : g true = !(g false) := h false
    cases e : g false
    · left
      funext b
      cases b
      · exact e
      · rw [k,e] <;> rfl
    · right
      funext b
      cases b
      · exact e
      · rw [k,e] <;> rfl
  · rintro (rfl | rfl) b <;> rfl

/-!
**Exercise 18.5 · Isomorphisms or all functions?** Require an endomorphism g of Bool to commute with every self-map, even a constant map. Determine g.

**Solution.** For any b use the constant map with value b and evaluate at false. One composite returns g b while the other returns b. This gives the identity pointwise, which conversely commutes with everything. Uniformity under arbitrary maps is a stronger demand than the symmetry tested by univalence.
-/

theorem uaAllMaps (g : Bool → Bool) :
    (∀ (k : Bool → Bool) x, g (k x) = k (g x)) ↔ g = id := by
  constructor
  · intro h
    exact funext (fun b => h (fun _ => b) false)
  · rintro rfl k x
    rfl

/-!
# 19. Subuniverses and the loss of information

The phrase universe of sets can sound like an instruction to delete higher paths everywhere. The swap makes that reading untenable. Its endpoints are sets. Erasing the paths between codes would erase precisely the distinction that a univalent universe of sets must retain.

## What a property costs

In intensional type theory call a type P a proposition if every two points in it are joined by a path. When a point p is given, this makes P contractible with center p. Moreover the path type between any two points a,b of a contractible type is contractible. If c reaches each x by k x, center the paths from a to b at the inverse of k a followed by k b. For any competing path, induct on it with endpoint b varying. The required equation is then inverse cancellation. In particular, between any two proofs of a proposition the entire path type contracts.

Take a family of propositions L over codes in a univalent universe. Form the subuniverse of pairs ⟨A,l⟩ with l a proof of L A. Decode by forgetting l. A path of pairs determines a path p of codes and a path from the transport of l to the second proof m. Conversely these data determine a path of pairs. The first round trip follows by J on a path of pairs. For the second, eliminate p first and then the path between proofs, obtaining reflexivity of the original data. By the preceding paragraph the second path type contracts for each p. Thus projection to p is an equivalence, by the projection argument of Chapter 17.

Transport along a path of pairs in the restricted decoding family equals transport along its projected path by J. Hence its comparison is the composite of path projection and the original univalent comparison, up to that identification. The composite of two equivalences is an equivalence. Compose their inverse functions in reverse order, cancel the middle pair and then the outer pair in each inverse law, and use Chapter 15. A pointwise identification of maps transfers the inverse laws by application at the relevant arguments. This proves univalence for the restricted decoding.

**Worked case.** The property of being a set is itself a proposition under function extensionality. Given two witnesses, fix endpoints a,b and paths p,q from a to b. The first witness makes the path type from a to b a proposition. Thus the type of paths between p and q is contractible, so the two answers agree. Use function extensionality four times. Applying the restriction argument to this property gives a univalent universe of sets. Its paths are equivalences of sets, hence are themselves sets. Here are details for the last assertion.

## Counting levels carefully

A dependent product of sets is a set. Function extensionality represents a path by pointwise paths, each a proposition, and the product of propositions is a proposition by function extensionality. Being a proposition is invariant under equivalence by moving both points to the other side, joining them there and using the inverse laws. To see that isContr T is a proposition, take two centers with contractions. Use the first contraction to join the centers. After transporting, the two fields are functions selecting paths in the contractible T. They agree pointwise by the contractibility of those path types, so function extensionality finishes. Thus isEquiv f, a product of these assertions, is a proposition. The pair path calculation just made shows that attaching such a field to functions between sets preserves sethood. This proves the assertion about equivalences. A type with set-valued paths is called a 1-type.

These arguments take place with explicit universe levels. If the codes under study form a type in a larger universe, the total space of those codes and their proofs may still live there. Nothing above constructs a small copy of every large proposition. Moving a proposition down to a specified smaller universe up to equivalence is a separate resizing principle.

## A test in ordinary equality

The following comparison uses Lean subtypes. It is a small model of the forgetful calculation on proof fields, with equality proofs stored in PLift. The second experiment replaces the property with a marked element. We will find that a comparison of underlying sets can then fail to lift.
-/

def uaForgetMark {L : U → Prop} (a b : Subtype L) :
    PLift (a = b) → PLift (a.val = b.val) :=
  fun p => ⟨congrArg Subtype.val p.down⟩

/-!
**Theorem 19.1 · Projection for proof fields.** The map taking an equality of subtype elements to equality of underlying points, in the lifted presentation, is an isomorphism.

**Proof.** Use subtype extensionality in the reverse direction. For both composites the input and output store proofs of the same proposition. Unpack the wrapper and use proof irrelevance.
-/

theorem uaSubtypeLaw {L : U → Prop} (a b : Subtype L) :
    ∃ e : Iso (PLift (a = b)) (PLift (a.val = b.val)),
      e.go = uaForgetMark a b := by
  refine ⟨⟨uaForgetMark a b, fun h => ⟨Subtype.ext h.down⟩, ?_, ?_⟩, rfl⟩
  · rintro ⟨_⟩
    rfl
  · rintro ⟨_⟩
    rfl

/-!
**Exercise 19.2 · An inclusion on underlying carriers.** For a predicate L on U, send each subtype element to its underlying point. If two such functions into a subtype agree after projection, show that the functions already agree.

**Solution.** At each input the projected equality gives a subtype equality by extensionality. Combine these equalities with function extensionality. This captures the uniqueness of a lift, conditional on the existence of both lifts.
-/

theorem uaMapLift {L : U → Prop} (s t : A → Subtype L)
    (h : ∀ x, (s x).val = (t x).val) : s = t := by
  funext x
  exact Subtype.ext (h x)

/-!
**Exercise 19.3 · An inclusion on objects with a chosen point.** Show that the Boolean interchange has no lift from the pointed set with mark false to itself. Give a change of target mark for which it lifts.

**Solution.** A lift to the original pointed set requires true to equal false. A lift to the set marked true requires true to equal true. Both tests reduce immediately. Remembering a mark has changed the allowed paths.
-/

theorem uaMarkMatters :
    ¬ Pointed uaSwap false false ∧ Pointed uaSwap false true := by
  constructor
  · intro k
    change true = false at k
    cases k
  · rfl

/-!
**Proposition 19.4 · Lifting a restricted isomorphism.** Suppose e from U to V identifies membership in L with membership in M at the corresponding point. There is an isomorphism of subtypes lying over e.

**Proof.** Send a member forward with the given implication. For a member y on the target side, first use the right inverse equation to see that the forward image of its preimage belongs to M. The converse implication puts this preimage in L. The underlying inverse laws now lift by subtype extensionality.
-/

theorem uaRestrictIso (e : Iso U V) (L : U → Prop) (M : V → Prop)
    (h : ∀ x, L x ↔ M (e.go x)) :
    ∃ k : Iso (Subtype L) (Subtype M), ∀ x, (k.go x).val = e.go x.val := by
  let g : Subtype L → Subtype M := fun x => ⟨e.go x.val, (h _).mp x.property⟩
  let b : Subtype M → Subtype L := fun y =>
    ⟨e.back y.val, (h _).mpr (by rw [e.right]; exact y.property)⟩
  exact ⟨⟨g, b, fun x => Subtype.ext (e.left x.val),
    fun y => Subtype.ext (e.right y.val)⟩, fun _ => rfl⟩

/-!
The distinction between a universe which is a set and a universe whose elements are sets now has an operational meaning. In the next part we will build a world with objects, arrows and a type of elements over each object. An arrow will be able to act on elements. The set-level calculation above will coexist with a nontrivial loop at the object Bool.
-/

/-!
# 20. Paths as arrows

When we last tried to make negation act by transport on a pair of points, the obstruction was already present in the index of the transport operation. We had asked it to consume a proof of equality in Lean. Can we design an index in which two parallel routes give observably different answers? It is tempting to begin by drawing two arrows. Before we assign any meaning to that drawing we need a rule for following one arrow by another.

## A strict interpretation

A groupoid has a type O of objects and, for each ordered pair of objects a and b, a type of arrows from a to b. Each object has a stationary arrow. Arrows with matching endpoints compose, and every arrow has an inverse. Composition is associative with stationary arrows as units. We require equalities of arrows in these laws. We use the word strict to signal that the laws hold at this level without having to supply further coherence data.

Write p then q in traversal order. The type checker prevents us from starting q in the wrong place. The word parallel will always mean that both sources and both targets agree. Parallel arrows need not agree. Equality of two arrows, once stated, is a Lean proposition. The arrows themselves are elements of a type. This is how we retain one level of path information. A groupoid with only one object has a group of arrows. Its unit, multiplication and group inverse are precisely the three operations just specified.

Objects may range over a larger universe than the arrows. For example, an object will soon be an entire small type while an arrow will contain a pair of functions between two particular small types. Keep track of this size difference when reading the parameters below.
-/

universe gu gv gw

structure GrpBase (O : Type gv) where
  Hom : O → O → Type gu
  unit : (a : O) → Hom a a
  seq : {a b c : O} → Hom a b → Hom b c → Hom a c
  inv : {a b : O} → Hom a b → Hom b a
  start : ∀ {a b} (p : Hom a b), seq (unit a) p = p
  finish : ∀ {a b} (p : Hom a b), seq p (unit b) = p
  assoc : ∀ {a b c d} (p : Hom a b) (q : Hom b c) (r : Hom c d),
    seq (seq p q) r = seq p (seq q r)
  outBack : ∀ {a b} (p : Hom a b), seq p (inv p) = unit a
  backOut : ∀ {a b} (p : Hom a b), seq (inv p) p = unit b

variable {O : Type gv} {G : GrpBase.{gu,gv} O} {i j k l : O}

/-!
## Cancelling an experiment

A useful way to discover the consequences of the laws is to ask whether an experimental setup hides differences. Suppose the last part of each trial is an identical return journey. Could two routes that differed earlier now look the same?

**Lemma 20.1 · Cancel a final leg.** If two parallel arrows followed by the same arrow r give equal composites, the original arrows are equal.

**Proof.** Append the inverse of r to each composite. Associativity lets us first perform r and its inverse. The out-and-back law makes this a stationary step at the old target. Removing that step gives the two original arrows.
-/

theorem grpCancelTail (G : GrpBase O) (p q : G.Hom i j)
    (r : G.Hom j k) (h : G.seq p r = G.seq q r) : p = q := by
  have e := congrArg (fun t => G.seq t (G.inv r)) h
  simpa only [G.assoc, G.outBack, G.finish] using e

/-!
**Exercise 20.2 · Cancel an initial leg.** Prove the corresponding cancellation for a common first arrow. Decide which way associativity has to be read.

**Solution.** Prepend the inverse of the common first arrow. Now the inverse followed by the arrow itself must be grouped as a single expression, so associativity is used from right to left. The back-and-out law and the left unit law erase the detour.
-/

theorem grpCancelHead (G : GrpBase O) (p : G.Hom i j)
    (q r : G.Hom j k) (h : G.seq p q = G.seq p r) : q = r := by
  have e := congrArg (fun t => G.seq (G.inv p) t) h
  simpa only [← G.assoc, G.backOut, G.start] using e

/-!
**Proposition 20.3 · A single test for reversal.** If following p by q gives the stationary arrow at the source of p, then q is the specified inverse of p.

**Proof.** The specified inverse passes exactly the same test. Both composites are the stationary arrow, so cancel the common initial p. There is no need to test the return trip at the other endpoint.
-/

theorem grpReverseUnique (G : GrpBase O) (p : G.Hom i j)
    (q : G.Hom j i) (h : G.seq p q = G.unit i) : q = G.inv p := by
  exact grpCancelHead G p q _ (h.trans (G.outBack p).symm)

/-!
**Corollary 20.4 · Turning twice.** Inverting an arrow twice returns the original arrow.

**Proof.** The original arrow is a return trip for its own inverse by the back-and-out law. Apply the single test to the inverse and reverse the resulting equality.
-/

theorem grpDoubleTurn (G : GrpBase O) (p : G.Hom i j) :
    G.inv (G.inv p) = p := by
  exact (grpReverseUnique G (G.inv p) p (G.backOut p)).symm

/-!
**Exercise 20.5 · Return from a composite.** Express the inverse of p then q using just the two individual inverses.

**Solution.** There is only one well-typed order in general. Try the inverse of q and then the inverse of p. To check this candidate, first reassociate so that q is next to its inverse. The resulting stationary arrow leaves the inverse of p unchanged. The two remaining arrows cancel as well. Uniqueness now identifies the candidate.
-/

theorem grpReverseOrder (G : GrpBase O) (p : G.Hom i j)
    (q : G.Hom j k) : G.inv (G.seq p q) = G.seq (G.inv q) (G.inv p) := by
  symm
  apply grpReverseUnique
  rw [G.assoc, ← G.assoc q, G.outBack, G.start, G.outBack]

/-!
## Changing the observer

Imagine timing a round trip at a different station. To compare its record with a loop based at the old station we must choose a connecting route. If p goes from i to j, a loop at i is seen from j by taking the inverse of p, going round the loop and finally taking p. This construction is called conjugation. The order changes if one writes composition in function order.
-/

def grpConj (G : GrpBase O) (p : G.Hom i j) (r : G.Hom i i) :=
  G.seq (G.inv p) (G.seq r p)

/-!
**Theorem 20.6 · Multiplication seen from another station.** Conjugating a composite of loops has the same effect as composing their conjugates.

**Proof.** In the two separate conjugates the closing journey of the first is p and the opening journey of the second is its inverse. Associate to the right, then group just these two journeys. They cancel. Removing the unit leaves the outward and returning journeys around both loops together.
-/

theorem grpConjProduct (G : GrpBase O) (p : G.Hom i j)
    (s t : G.Hom i i) :
    grpConj G p (G.seq s t) = G.seq (grpConj G p s) (grpConj G p t) := by
  unfold grpConj
  simp only [G.assoc]
  rw [← G.assoc p, G.outBack, G.start]

/-!
**Exercise 20.7 · No loss of loops.** Prove that conjugating along the reversed route undoes conjugation along the original route.

**Solution.** Inverting the reversed route returns p. After reassociation the outermost p meets its inverse at the start of the first conjugate. The pair at the other end also disappears. The two unit laws then return the original loop. Applying this result to the reversed route gives the other inverse law after double reversal.
-/

theorem grpConjUndo (G : GrpBase O) (p : G.Hom i j) (r : G.Hom i i) :
    grpConj G (G.inv p) (grpConj G p r) = r := by
  unfold grpConj
  simp only [grpDoubleTurn, G.assoc, G.outBack, G.finish]
  rw [← G.assoc, G.outBack, G.start]

/-!
# 21. Families that remember a journey

Think of copying the same two labels onto the opposite banks of a river. Two ferries connect the banks. On one ferry a label is kept, on the other it is exchanged. A round trip using different ferries changes a label. Returning by the very same ferry restores it. An account that records only which bank was visited cannot predict the label at the end.

## Transport as structure

For each object i of a groupoid G choose a set E i. Here a set is represented by a Lean type whose ordinary equality is proposition-valued. To each arrow p from i to j assign a function from E i to E j. Ask that a stationary arrow act as the identity and that composing arrows act like applying their functions in sequence. This is a covariant functor to sets, also called a set-valued family on G. The function belonging to an arrow is its action or transport.

We state the two laws on elements. A law about function equality follows by function extensionality. This choice keeps the types of intermediate values visible. In particular, applying the second action before the first can fail to make sense even when both fibers happen to have the same cardinality.
-/

structure GrpFamily {O : Type gv} (G : GrpBase.{gu,gv} O)
    (E : O → Type gw) where
  act : {a b : O} → G.Hom a b → E a → E b
  act_id : ∀ {a} (x : E a), act (G.unit a) x = x
  act_seq : ∀ {a b c} (p : G.Hom a b) (q : G.Hom b c) (x : E a),
    act (G.seq p q) x = act q (act p x)

variable {E D : O → Type gw}

/-!
**Lemma 21.1 · Reverse action.** Acting by p and then by its inverse restores every element of the source fiber.

**Proof.** Read the composition law backwards. The resulting single arrow is the composite of p with its inverse, hence stationary. Apply the stationary action law.
-/

theorem grpActReturn (F : GrpFamily G E) (p : G.Hom i j) (a : E i) :
    F.act (G.inv p) (F.act p a) = a := by
  rw [← F.act_seq, G.outBack, F.act_id]

/-!
**Exercise 21.2 · Recover a target.** Begin in the target fiber instead. Verify the other inverse law without using double reversal.

**Solution.** Combine the inverse followed by the forward arrow into one action, then use the back-and-out law at the target. The stationary action there is the identity. Both inverse laws consequently hold even when the action at an arrow was specified only as a function.
-/

theorem grpActRecover (F : GrpFamily G E) (p : G.Hom i j) (b : E j) :
    F.act p (F.act (G.inv p) b) = b := by
  rw [← F.act_seq, G.backOut, F.act_id]

/-!
The two proofs supply precisely the missing fields of an isomorphism. We package their data as transport. One may now take a loop and observe a permutation of the fiber at its base. This action of loops is called monodromy.
-/

def grpTransport (F : GrpFamily G E) (p : G.Hom i j) : Iso (E i) (E j) :=
  ⟨F.act p, F.act (G.inv p), grpActReturn F p, grpActRecover F p⟩

/-!
**Proposition 21.3 · Solve a transport equation.** Transport of a along p equals b if and only if transport of b along the inverse equals a.

**Proof.** In the forward direction replace b with the image of a and cancel the return trip. In the reverse direction replace a with the backward image of b and cancel the opposite trip.
-/

theorem grpActSolve (F : GrpFamily G E) (p : G.Hom i j)
    (a : E i) (b : E j) :
    F.act p a = b ↔ F.act (G.inv p) b = a := by
  constructor
  · intro h
    rw [← h, grpActReturn]
  · intro h
    rw [← h, grpActRecover]

/-!
## Observing a difference

Return to the ferries. Given two outward routes p and q, there are two ways of making a comparison. We can compare the arriving labels directly. We can also follow the first route out and the second route back and inspect only the starting bank.

**Theorem 21.4 · The difference loop.** For any two parallel arrows p and q and input a, the two outputs agree exactly when the loop p then the inverse of q fixes a.

**Proof.** Expand the loop action and use the transport equation for q. After reversing the equality of outputs this equation is exactly the requested equivalence. The statement concerns one label. The loop might move other labels even when it fixes this one.
-/

theorem grpDifference (F : GrpFamily G E) (p q : G.Hom i j) (a : E i) :
    F.act p a = F.act q a ↔ F.act (G.seq p (G.inv q)) a = a := by
  rw [F.act_seq, eq_comm]
  exact grpActSolve F q a (F.act p a)

/-!
**Exercise 21.5 · Route independence.** Show that the action depends only on endpoints for all possible trips exactly when all loops fix all inputs. Does the proof require that the base be connected?

**Solution.** Compare each loop to the stationary arrow at its base. In the other direction compare any two parallel arrows by their difference loop. The argument uses only the arrows already under discussion and makes no choice of a route between arbitrary objects.
-/

theorem grpRoutes (F : GrpFamily G E) :
    (∀ (a b : O) (p q : G.Hom a b) (x : E a), F.act p x = F.act q x) ↔
    (∀ (a : O) (r : G.Hom a a) (x : E a), F.act r x = x) := by
  constructor
  · intro h a r x
    exact (h a a r (G.unit a) x).trans (F.act_id x)
  · intro h a b p q x
    exact (grpDifference F p q x).mpr (h a _ x)

/-!
## Natural choices

A section assigns a value to every object and requires the choices to agree under every transport. The second requirement has real content. An arbitrary collection of labels on banks might fail it. In particular, the selected label at an object must be fixed by each of its loops. A map of families consists of functions between corresponding fibers that commute with all transports. Such a map is a natural transformation. A section is the special case in which the source is the constant family on one point.
-/

def grpCoherent (F : GrpFamily G E) (s : ∀ a, E a) : Prop :=
  ∀ {a b} (p : G.Hom a b), F.act p (s a) = s b

def grpNatural (F : GrpFamily G E) (H : GrpFamily G D)
    (f : ∀ a, E a → D a) : Prop :=
  ∀ {a b} (p : G.Hom a b) (x : E a), f b (F.act p x) = H.act p (f a x)

/-!
**Proposition 21.6 · A change of labels.** If a section of F is coherent and a map from F to H is natural, applying that map in every fiber produces a coherent section of H.

**Proof.** Start at the target of an arbitrary arrow. Replace the chosen target label by the transport of the chosen source label in F. Naturality moves the change of labels across that transport. This gives the transport in H of the new source label.
-/

theorem grpMapSection (F : GrpFamily G E) (H : GrpFamily G D)
    (s : ∀ a, E a) (hs : grpCoherent F s) (f : ∀ a, E a → D a)
    (hf : grpNatural F H f) : grpCoherent H (fun a => f a (s a)) := by
  intro a b p
  exact (hf p (s a)).symm.trans (congrArg (f b) (hs p))

/-!
**Exercise 21.7 · Reflecting coherence.** Suppose each component of a natural map is injective. Show that a choice is coherent if its image is coherent.

**Solution.** For each arrow apply the component at the target to both sides of the proposed coherence equation. Naturality turns the transported side into transport in H. The resulting equality holds by the hypothesis on the image. Injectivity at the target removes the component. Injectivity at the source alone would be applied in the wrong fiber.
-/

theorem grpReflectSection (F : GrpFamily G E) (H : GrpFamily G D)
    (s : ∀ a, E a) (f : ∀ a, E a → D a) (hf : grpNatural F H f)
    (inj : ∀ a (x y : E a), f a x = f a y → x = y)
    (hs : grpCoherent H (fun a => f a (s a))) : grpCoherent F s := by
  intro a b p
  exact inj b _ _ ((hf p (s a)).trans (hs p))

/-!
# 22. Which families can serve as universes?

Think of an object in the base as a code. Its fiber is what the code means. An arrow between codes tells us how to turn an element of the first interpretation into an element of the second. Thus the transport isomorphism from Chapter 21 supplies a canonical comparison. The transport belongs to the family. We have no freedom to substitute a different bijection chosen just to make a counting argument work.

## Testing the comparison

We restrict to families whose fibers and base arrow types lie at the same universe level. This ensures that the comparison fits the definition of isomorphism in Chapter 2. A family is full if every isomorphism between two interpretations comes from an arrow between the corresponding codes. It is faithful if two parallel arrows giving equal isomorphisms are equal. These are the usual fullness and faithfulness conditions for the functor to the groupoid of sets and bijections.

For the set-valued semantics here, call the family univalent if on every pair of objects the canonical comparison is the forward function of an isomorphism. In this definition there is no demand that every small set occur as a fiber. Coverage of a proposed collection of sets is a separate question. Closure under type constructors is another.
-/

variable {L : O → Type gu}

def grpFull (F : GrpFamily G L) : Prop :=
  ∀ (a b : O) (e : Iso (L a) (L b)),
    ∃ p : G.Hom a b, grpTransport F p = e

def grpFaithful (F : GrpFamily G L) : Prop :=
  ∀ (a b : O) (p q : G.Hom a b),
    grpTransport F p = grpTransport F q → p = q

def grpUnivalent (F : GrpFamily G L) : Prop :=
  ∀ a b, ∃ e : Iso (G.Hom a b) (Iso (L a) (L b)),
    e.go = fun p => grpTransport F p

/-!
**Proposition 22.1 · Existence of paths.** Every univalent family is full.

**Proof.** At the desired pair of objects take the inverse image of the requested isomorphism by the supplied comparison. The right inverse law recovers the isomorphism, since the forward map agrees with transport.
-/

theorem grpOnto (F : GrpFamily G L) (uF : grpUnivalent F) :
    grpFull F := by
  intro a b e
  obtain ⟨d, hd⟩ := uF a b
  refine ⟨d.back e, ?_⟩
  have h := d.right e
  rw [hd] at h
  exact h

/-!
**Proposition 22.2 · Detection of paths.** Every univalent family is faithful.

**Proof.** Apply the inverse comparison to the equality of transport isomorphisms. Both composites are identity functions on arrows by the left inverse law. This argument takes place in a fixed arrow type.
-/

theorem grpDetect (F : GrpFamily G L) (uF : grpUnivalent F) :
    grpFaithful F := by
  intro a b p q h
  obtain ⟨d, hd⟩ := uF a b
  have g : d.go p = d.go q := by rw [hd]; exact h
  exact (d.left p).symm.trans ((congrArg d.back g).trans (d.left q))

/-!
## Recovering data from existence

Suppose a colleague has checked both tests but gives us only assertions in Prop. To define a map taking each isomorphism to its realizing arrow, the missing step in Lean is a selection from a proposition. We state that step explicitly. In the particular universe constructed in the next chapter we will have the realizing arrow in hand and will avoid this use of choice.

**Theorem 22.3 · Fullness and faithfulness suffice.** In Lean with classical choice, a full and faithful family is univalent in the stated sense.

**Proof.** Select an arrow for each isomorphism using fullness. Use this selection as the backward function. The specification of the selection gives the right inverse law immediately. For the left law, the selected realization of the transport of p has exactly the same transport as p. Faithfulness identifies the two arrows.
-/

theorem grpCriterion (F : GrpFamily G L) (onto : grpFull F)
    (inj : grpFaithful F) : grpUnivalent F := by
  intro a b
  let s := fun e => Classical.choose (onto a b e)
  have hs (e) : grpTransport F (s e) = e :=
    Classical.choose_spec (onto a b e)
  exact ⟨⟨fun p => grpTransport F p, s,
    fun p => inj a b _ p (hs _), hs⟩, rfl⟩

/-!
**Exercise 22.4 · The fiber test with data.** Suppose for every pair of objects and every isomorphism of their fibers we are given a contraction of the corresponding fiber of the comparison. Establish univalence by the extraction of Chapter 5.

**Solution.** Fix two objects. The function under consideration now has domain their arrow type and codomain the type of isomorphisms. The supplied contractions are exactly the inputs to Theorem 5.1 for this function. Its output includes equality of forward functions, which is the whole remaining requirement.
-/

theorem grpGivenCenters (F : GrpFamily G L)
    (h : ∀ a b (e : Iso (L a) (L b)),
      Contraction (Fiber (fun p : G.Hom a b => grpTransport F p) e)) :
    grpUnivalent F := by
  intro a b
  exact fromFibers _ (h a b)

/-!
## Observing forward maps only

The backward function is unlikely to be the easiest part of a transport computation. It would be convenient to test isomorphisms by observing only their forward functions. In ordinary Lean types we can do so. The proof uses the fact that the inverse laws themselves have proposition type. One should revisit this point before using a record of two-sided inverse data for higher types.

**Lemma 22.5 · Extensionality of isomorphisms.** Two isomorphisms of sets agree if their forward functions give the same value at every input.

**Proof.** At a target y, apply the second forward map to the first backward image of y. The hypothesis and the first right inverse law give y. Apply the second backward map and use its left inverse law. The two backward images agree. Function extensionality identifies each pair of functions. After substitution the remaining fields are proposition proofs, so proof irrelevance finishes.
-/

theorem grpIsoExt (e d : Iso U V) (h : ∀ x, e.go x = d.go x) :
    e = d := by
  have hf := funext h
  have hb : e.back = d.back := by
    funext y
    have k : d.go (e.back y) = y := (h _).symm.trans (e.right y)
    exact (d.left _).symm.trans (congrArg d.back k)
  cases e
  cases d
  cases hf
  cases hb
  rfl

/-!
**Exercise 22.6 · Read a path from its action.** In a univalent family show that two parallel arrows agree if and only if every element gives identical outputs under them.

**Solution.** Equality of arrows gives identical outputs by substitution. In the other direction, apply extensionality of isomorphisms to the two transports, whose forward functions are the given actions. Detection of paths now returns equality of the arrows.
-/

theorem grpReadPath (F : GrpFamily G L) (uF : grpUnivalent F)
    (p q : G.Hom i j) :
    p = q ↔ ∀ x, F.act p x = F.act q x := by
  constructor
  · intro h x
    rw [h]
  · intro h
    exact grpDetect F uF i j p q (grpIsoExt _ _ h)

/-!
**Exercise 22.7 · When is a loop stationary?** Give a criterion involving only elements of the fiber for a loop of a univalent family to be stationary.

**Solution.** Use the previous exercise with one arrow stationary. Its action on every point is that point, by the first family law. Thus every point must be fixed. In particular, even an empty fiber has at most one loop in such a universe.
-/

theorem grpStationary (F : GrpFamily G L) (uF : grpUnivalent F)
    (p : G.Hom i i) :
    p = G.unit i ↔ ∀ x, F.act p x = x := by
  rw [grpReadPath F uF]
  simp only [F.act_id]

/-!
# 23. The groupoid of small sets

We can now implement the proposal that every isomorphism should determine a path. At level u take the objects to be the Lean types at level u. The type of these objects lies one universe higher. Between two objects take as arrows the isomorphisms of Chapter 2. It remains to construct the groupoid operations, to make the intended decoding into a family and to identify the comparison induced by its action.

## The arithmetic of arrows

The identity uses the identity function in both directions. The inverse exchanges the two maps and their inverse laws. For a composite, the forward map visits the middle object on the way out. To travel back we undo the last map first. The proofs of cancellation in the definition use precisely the two cancellations at the middle object and then the cancellations at the endpoints.
-/

def grpId (T : Type u) : Iso T T :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def grpInv (e : Iso U V) : Iso V U :=
  ⟨e.back, e.go, e.right, e.left⟩

def grpSeq (e : Iso U V) (d : Iso V W) : Iso U W where
  go x := d.go (e.go x)
  back z := e.back (d.back z)
  left x := by rw [d.left, e.left]
  right z := by rw [e.right, d.right]

/-!
**Lemma 23.1 · Identity and associativity.** Both unit laws and associativity hold for these composites.

**Proof.** For the unit laws evaluate the forward functions at x. The inserted identity disappears, whether it was applied to x or to the image of x. For associativity the two parenthesizations evaluate to three successive applications in the same order. In each case Lemma 22.5 upgrades the pointwise calculation to equality of arrows.
-/

theorem grpIsoLaws {T : Type u} (e : Iso U V) (d : Iso V W)
    (c : Iso W T) :
    grpSeq (grpId U) e = e ∧ grpSeq e (grpId V) = e ∧
    grpSeq (grpSeq e d) c = grpSeq e (grpSeq d c) := by
  exact ⟨grpIsoExt _ _ (fun _ => rfl), grpIsoExt _ _ (fun _ => rfl),
    grpIsoExt _ _ (fun _ => rfl)⟩

/-!
**Exercise 23.2 · Reversal.** Verify the two inverse laws as equalities of isomorphisms. Which cancellation is used in each direction?

**Solution.** On an input of U the composite applies the forward function and then the backward function. Use the left inverse law of e. On an input of V the order is reversed and the right inverse law applies. Both calculations give identity maps. Use extensionality again.
-/

theorem grpIsoReturns (e : Iso U V) :
    grpSeq e (grpInv e) = grpId U ∧ grpSeq (grpInv e) e = grpId V := by
  exact ⟨grpIsoExt _ _ e.left, grpIsoExt _ _ e.right⟩

/-!
These verifications build a groupoid. To project a unit law from the conjunction in Lemma 23.1 we can fill the two unused slots with identity isomorphisms. Decoding sends a code to the small set it already specifies. On each arrow use its forward map. The family laws then hold by computation on an arbitrary element.
-/

def grpSet : GrpBase.{u,u+1} (Type u) where
  Hom := Iso
  unit := grpId
  seq := grpSeq
  inv := grpInv
  start p := (grpIsoLaws p (grpId _) (grpId _)).1
  finish p := (grpIsoLaws p (grpId _) (grpId _)).2.1
  assoc p q r := (grpIsoLaws p q r).2.2
  outBack p := (grpIsoReturns p).1
  backOut p := (grpIsoReturns p).2

def grpDecode : GrpFamily grpSet.{u} (fun T => T) where
  act e x := e.go x
  act_id _ := rfl
  act_seq _ _ _ := rfl

/-!
## A comparison one can compute

There is a potential trap. We chose the right arrow types by design. An arbitrary action on these arrow types could forget some of the information. The comparison must be calculated from the decoding, even in this example.

**Proposition 23.3 · Compute the comparison.** For every isomorphism e of small sets, regarding it as an arrow and then taking its transport under decoding gives e itself.

**Proof.** The reconstructed forward map is the action on e. This sends x to the forward image under e by definition of decoding. Apply the extensionality lemma. In particular, the proof makes no appeal to any equality between the source and target sets in Lean.
-/

theorem grpBeta (e : Iso U V) :
    grpTransport grpDecode (i := U) (j := V) e = e := by
  exact grpIsoExt _ _ (fun _ => rfl)

/-!
**Theorem 23.4 · A univalent decoding.** The family of small sets over their groupoid of isomorphisms is univalent in the sense of Chapter 22.

**Proof.** For each pair of objects take the identity isomorphism on the set of isomorphisms. The equality of its forward map with the canonical comparison follows by function extensionality from the calculation above. This supplies the actual comparison required in the definition.
-/

theorem grpUniverse : grpUnivalent grpDecode.{u} := by
  intro X Y
  exact ⟨grpId (Iso X Y), funext (fun e => (grpBeta e).symm)⟩

/-!
## A worked change of representation

One programmer ships a bit as a Boolean. Another represents it as a choice between two singleton sets. Here the sum has two tagged constructors. On each side there is a single payload. Send false to the left and true to the right. The return map reads the tag and discards the payload. These maps are inverse because each tag carries just one possible payload.
-/

def grpTag : Iso Bool (Sum Unit Unit) where
  go b := if b then .inr () else .inl ()
  back s := match s with
    | .inl _ => false
    | .inr _ => true
  left b := by cases b <;> rfl
  right s := by cases s <;> rfl

/-!
**Example 23.5 · A path to a different representation.** The path given by the tag encoding takes true to the right injection. Reversing that path takes the left injection to false.

**Proof.** In this family we evaluate an arrow by its forward map. On true that map takes the right branch. Reversal exchanges the two maps, so evaluation of a left injection uses the left branch of the tag reader.
-/

theorem grpTagRun :
    grpDecode.act (a := Bool) (b := Sum Unit Unit) grpTag true =
      Sum.inr () ∧
    grpDecode.act (a := Sum Unit Unit) (b := Bool)
      (grpInv grpTag) (.inl ()) = false := by
  exact ⟨rfl, rfl⟩

/-!
**Exercise 23.6 · A pointed comparison.** Suppose e is a path between two codes and a and b are chosen points of their decodings. Reformulate compatibility of the chosen points as an assertion about every point in the target, using the singleton predicate.

**Solution.** Compatibility says that decoding acts on a by sending it to b. The action is the forward function of e. Theorem 3.1 identifies this with the assertion that pulling each target point back along e gives a precisely when the target point was b. This description will identify the arrows between pointed objects in the next chapter.
-/

theorem grpTagPoint (e : Iso U V) (a : U) (b : V) :
    grpDecode.act (a := U) (b := V) e a = b ↔
      ∀ y, e.back y = a ↔ y = b := by
  exact singleton e a b

/-!
# 24. The groupoid of elements

The usual dependent pair remembers both its index and a point above the index. To describe a path between such pairs, one must remember how the index changed. A bare equality of the second coordinates could even be ill-typed. We will build the groupoid of elements of a family, often called its Grothendieck construction in this setting. The resulting computation explains why a loop can disappear when we mark one point.

## Arrows above an arrow

**Figure 24 · An arrow over p.** The upper arrow records p together with agreement of the transported element and v. Projection sends the entire arrow to p.

Take the objects to be dependent pairs. From the pair s to the pair t take as arrow an arrow p between their first coordinates with a certificate that p transports the second coordinate of s to that of t. The certificate is proposition-valued since the fibers are sets. Projecting an arrow forgets just this certificate.
-/

def grpAbove (F : GrpFamily G E) (s t : Sigma E) :=
  {p : G.Hom s.1 t.1 // F.act p s.2 = t.2}

/-!
**Lemma 24.1 · Composing certificates.** For two successive arrows of pairs, the composite of their base arrows satisfies the point condition between the outer pairs.

**Proof.** Expand the action on the composite using the family law. Substitute the first point condition in the input of the second action. The remaining equality is precisely the second point condition.
-/

theorem grpJoinCert (F : GrpFamily G E) {s t z : Sigma E}
    (p : grpAbove F s t) (q : grpAbove F t z) :
    F.act (G.seq p.val q.val) s.2 = z.2 := by
  rw [F.act_seq, p.property, q.property]

/-!
**Exercise 24.2 · Reversing a certificate.** Show that the inverse of the underlying arrow carries the marked target back to the marked source.

**Solution.** Apply the forward implication of Proposition 21.3 to the given certificate. This works whether or not transport between the two fibers has any other description.
-/

theorem grpReturnCert (F : GrpFamily G E) {s t : Sigma E}
    (p : grpAbove F s t) :
    F.act (G.inv p.val) t.2 = s.2 := by
  exact (grpActSolve F p.val s.2 t.2).mp p.property

/-!
The stationary arrow acts as the identity and preserves any chosen mark. The two results give the remaining operations. For each groupoid law it suffices to compare the underlying arrows. Subtype extensionality removes the proof fields, leaving just the corresponding law in G. This is the precise benefit of a set-valued family here. If equality inside each fiber carried additional path data, we would have to compare certificates as well.
-/

def grpElements (F : GrpFamily G E) : GrpBase (Sigma E) where
  Hom := grpAbove F
  unit s := ⟨G.unit s.1, F.act_id s.2⟩
  seq p q := ⟨G.seq p.val q.val, grpJoinCert F p q⟩
  inv p := ⟨G.inv p.val, grpReturnCert F p⟩
  start p := Subtype.ext (G.start p.val)
  finish p := Subtype.ext (G.finish p.val)
  assoc p q r := Subtype.ext (G.assoc p.val q.val r.val)
  outBack p := Subtype.ext (G.outBack p.val)
  backOut p := Subtype.ext (G.backOut p.val)

/-!
## The lifting property

Specify a starting pair and a base arrow out of its index. There appears to be a choice of endpoint in the target fiber followed by a choice of an arrow to that endpoint. In fact both are forced. The distinction between this fact and uniqueness of base arrows is crucial in applications to coverings.

**Theorem 24.3 · Lift a route.** Given a base arrow p from i to j and a starting point x over i, there exists a point y over j and an arrow of pairs over p from the marked i to the marked j. Every such target point is the transport of x along p.

**Proof.** Put the transported value at the target. The arrow p carries the starting mark there by reflexivity. Conversely any such arrow projects to p, so its certificate says that the transported value is the target. Reverse that equality to obtain the prescribed orientation.
-/

theorem grpLiftRoute (F : GrpFamily G E) (p : G.Hom i j) (x : E i) :
    (∃ y : E j, ∃ r : grpAbove F ⟨i,x⟩ ⟨j,y⟩, r.val = p) ∧
    ∀ (y : E j) (r : grpAbove F ⟨i,x⟩ ⟨j,y⟩),
      r.val = p → y = F.act p x := by
  refine ⟨⟨F.act p x, ⟨p,rfl⟩, rfl⟩, ?_⟩
  intro y r h
  rw [← h]
  exact r.property.symm

/-!
**Corollary 24.4 · Faithful projection.** For given endpoint pairs, arrows with equal projections agree.

**Proof.** Once we have the same base arrow, the two certificates are proofs of the same proposition. Apply subtype extensionality. Combining this with the previous theorem gives uniqueness of the lift after the targets are identified.
-/

theorem grpProjectInjective (F : GrpFamily G E) {s t : Sigma E}
    (p q : grpAbove F s t) (h : p.val = q.val) : p = q := by
  exact Subtype.ext h

/-!
**Exercise 24.5 · The stabilizer.** Which loops at i lift to loops at the pair formed from i and x?

**Solution.** The certificate of a lifted loop asserts that the action of its projected loop fixes x. Substitute the given projection. Conversely, a fixed point equation is already the needed certificate. The resulting collection of loops is called the stabilizer of x.
-/

theorem grpStabilizer (F : GrpFamily G E) (x : E i) (p : G.Hom i i) :
    (∃ q : grpAbove F ⟨i,x⟩ ⟨i,x⟩, q.val = p) ↔ F.act p x = x := by
  constructor
  · rintro ⟨q,h⟩
    rw [← h]
    exact q.property
  · exact fun h => ⟨⟨p,h⟩, rfl⟩

/-!
**Example 24.6 · The groupoid of pointed sets.** In the groupoid of elements of the decoding of Chapter 23, the arrows between two marked codes correspond bijectively to the isomorphisms that preserve the chosen points.

**Proof.** Expand the objects and arrows. The underlying arrow is an isomorphism, and the point certificate says that its forward map takes the first chosen point to the second. Thus the identity functions on the records give the comparison in both directions. Both composites reduce to the identity.
-/

theorem grpPointedUniverse (a : U) (b : V) :
    ∃ e : Iso ((grpElements grpDecode).Hom ⟨U,a⟩ ⟨V,b⟩)
      {p : Iso U V // Pointed p a b}, ∀ p, (e.go p).val = p.val := by
  exact ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩, fun _ => rfl⟩

/-!
# 25. How path induction works in the model

Fix a starting object i. Keep a full travel diary by recording the current endpoint j together with the arrow taken from i to j. Even a loop at i can leave us with a different diary. Nevertheless there will be exactly one arrow between any two diaries. This combination of facts is the essential feature of based path induction in our setting.

## A family represented by an object

Over j place the set of arrows from i to j. Transport along a further arrow q appends q to the diary. The right unit law shows that a stationary move leaves a diary unchanged. Associativity, read from right to left, verifies the composition rule. This family is called the covariant representable at i.
-/

def grpPaths (G : GrpBase O) (i : O) :
    GrpFamily G (fun b => G.Hom i b) where
  act q p := G.seq p q
  act_id p := G.finish p
  act_seq q r p := (G.assoc p q r).symm

/-!
**Theorem 25.1 · Evaluation at one arrow.** Given a natural transformation from the representable at i to a set-valued family F, its value at any arrow p from i to j is obtained by transporting its value at the stationary arrow of i along p.

**Proof.** Apply naturality along p to the stationary diary at i. In the representable, transport appends p to that diary, giving p by the left unit law. In F we transport its chosen value. Equating the results gives the claim.
-/

theorem grpYonedaEval (F : GrpFamily G L)
    (f : ∀ b, G.Hom i b → L b) (h : grpNatural (grpPaths G i) F f)
    (p : G.Hom i j) : f j p = F.act p (f i (G.unit i)) := by
  have w := h p (G.unit i)
  change f j (G.seq (G.unit i) p) = _ at w
  rw [G.start] at w
  exact w

/-!
**Exercise 25.2 · Prescribe the value.** Given any x over i, construct a natural transformation with value x at the stationary arrow.

**Solution.** The preceding result forces our hand. At p use the transport of x along p. Naturality requires that transport on a composite coincide with transport in two stages. This is the family composition law, and the value at the stationary arrow is x by the unit law.
-/

theorem grpYonedaBuild (F : GrpFamily G L) (x : L i) :
    ∃ f : ∀ b, G.Hom i b → L b,
      grpNatural (grpPaths G i) F f ∧ f i (G.unit i) = x := by
  refine ⟨fun _ p => F.act p x, ?_, F.act_id x⟩
  intro a b q p
  exact F.act_seq p q x

/-!
**Corollary 25.3 · The uniqueness clause.** Two such natural transformations taking the same value at the stationary arrow are equal as families of functions.

**Proof.** Evaluate both transformations at an arbitrary endpoint and diary. Apply Theorem 25.1 twice. The two resulting values are transports of equal inputs along the very same diary. Two applications of function extensionality give the equality of families. Together these statements are the covariant Yoneda lemma for our groupoids and sets.
-/

theorem grpYonedaUnique (F : GrpFamily G L)
    (f g : ∀ b, G.Hom i b → L b)
    (hf : grpNatural (grpPaths G i) F f)
    (hg : grpNatural (grpPaths G i) F g)
    (h : f i (G.unit i) = g i (G.unit i)) : f = g := by
  funext b p
  rw [grpYonedaEval F f hf p, grpYonedaEval F g hg p, h]

/-!
## The total space of diaries

In the groupoid of elements a diary is a pair consisting of its endpoint and its arrow from i. An arrow from one diary to a second diary must extend the first arrow to the second. To construct it undo the first arrow, then follow the second. To show that nothing else works use cancellation at the beginning of the route.
-/

def grpDiaries (G : GrpBase O) (i : O) :=
  grpElements (grpPaths G i)

def grpOrigin (G : GrpBase O) (i : O) : Sigma (fun b => G.Hom i b) :=
  ⟨i,G.unit i⟩

/-!
**Proposition 25.4 · A unique route between diaries.** For any two diaries s and t with the same starting object, the type of arrows from s to t in the groupoid of diaries has a specified contraction.

**Proof.** Use the inverse of the first diary followed by the second. Appending this to the first diary gives the second by associativity and cancellation. For any other arrow its certificate says precisely that the same extension works. Cancel the common first diary. Equality of projections implies equality of arrows of diaries.
-/

theorem grpDiaryCenter (G : GrpBase O) {i : O}
    (s t : Sigma (fun b => G.Hom i b)) :
    ∃ c : Contraction ((grpDiaries G i).Hom s t),
      c.center.val = G.seq (G.inv s.2) t.2 := by
  have h : G.seq s.2 (G.seq (G.inv s.2) t.2) = t.2 := by
    rw [← G.assoc, G.outBack, G.start]
  refine ⟨⟨⟨_,h⟩, ?_⟩, rfl⟩
  intro q
  exact Subtype.ext (grpCancelHead G s.2 _ _ (h.trans q.property.symm))

/-!
**Exercise 25.5 · A shorter journey from the origin.** Construct the route from the stationary diary to a diary t without using an inverse.

**Solution.** Use the recorded arrow of t itself. The certificate says that this arrow appended to a stationary arrow gives the same arrow, which is the left unit law.
-/

theorem grpFromOrigin (G : GrpBase O) {i : O}
    (t : Sigma (fun b => G.Hom i b)) :
    ∃ p : (grpDiaries G i).Hom (grpOrigin G i) t, p.val = t.2 := by
  exact ⟨⟨t.2, G.start t.2⟩, rfl⟩

/-!
## A dependent eliminator

Now let the output set depend on both endpoint and diary. The appropriate input for our elimination problem is a family on the groupoid of diaries. In particular it must know how to move outputs along extensions of diaries. Giving arbitrary unrelated sets at the diaries would fail to specify such an input.

**Theorem 25.6 · Based elimination for set-valued motives.** Given such a family M and an output at the stationary diary, there exists a coherent section of M whose value there equals the given output.

**Proof.** Use the route of Exercise 25.5 to send the given output to each diary. For coherence, the route to s followed by an extension q has underlying arrow the diary of s followed by the projection of q. By the certificate of q this is the diary at the target. Equality of the routes and the action law therefore give the required equation. At the origin this route is stationary and the unit law gives the prescribed value.
-/

theorem grpBasedElim (G : GrpBase O) (i : O)
    {B : Sigma (fun b => G.Hom i b) → Type gw}
    (M : GrpFamily (grpDiaries G i) B) (d : B (grpOrigin G i)) :
    ∃ s : ∀ t, B t, grpCoherent M s ∧ s (grpOrigin G i) = d := by
  let r : ∀ t, (grpDiaries G i).Hom (grpOrigin G i) t :=
    fun t => ⟨t.2, G.start t.2⟩
  refine ⟨fun t => M.act (r t) d, ?_, M.act_id d⟩
  intro a b q
  have h : (grpDiaries G i).seq (r a) q = r b :=
    Subtype.ext q.property
  exact (M.act_seq _ _ _).symm.trans (congrArg (fun p => M.act p d) h)

/-!
**Exercise 25.7 · Uniqueness from the computation at the origin.** Two coherent sections with the same origin value agree everywhere.

**Solution.** Take the arrow to the diary in question from Exercise 25.5. Rewrite both values using coherence along that arrow. Apply transport to the given equality and use function extensionality. Notice that the argument moves the endpoint together with the diary. Restricting in advance to loops at a fixed endpoint would disallow the very arrows used here.
-/

theorem grpBasedUnique (G : GrpBase O) (i : O)
    {B : Sigma (fun b => G.Hom i b) → Type gw}
    (M : GrpFamily (grpDiaries G i) B) (s t : ∀ a, B a)
    (hs : grpCoherent M s) (ht : grpCoherent M t)
    (h : s (grpOrigin G i) = t (grpOrigin G i)) : s = t := by
  funext a
  obtain ⟨p,_⟩ := grpFromOrigin G a
  exact (hs p).symm.trans ((congrArg (M.act p) h).trans (ht p))

/-!
The computation in Theorem 25.6 is an equality furnished by a family law. We have proved an elimination property with propositional computation for these motives. A semantics of an entire type theory also has to interpret substitution, its interaction with the eliminator, and any requested judgmental computation rules. None of these further tasks follows merely by counting arrows in the groupoid of diaries.
-/

/-!
# 26. The two loops of a bit

At the Boolean code of the universe of Chapter 23, we can measure every loop by a single observation. Ask where false goes. This is stronger than reading off the image of every element as in Chapter 22. The measurement even describes the multiplication of loops. It is worth doing the calculation in full because its analogues fail quickly for larger sets.

## Two candidates

Negation exchanges the two constructors of Bool. Applying it twice gives back either input. Consequently it supplies an isomorphism in both directions, and therefore a loop at the Boolean code.
-/

def grpSwap : Iso Bool Bool :=
  ⟨Bool.not, Bool.not, by intro b; cases b <;> rfl,
    by intro b; cases b <;> rfl⟩

def grpBitLoop (b : Bool) : Iso Bool Bool :=
  if b then grpSwap else grpId Bool

/-!
**Lemma 26.1 · Opposite images.** For any Boolean isomorphism, the image of true is the negation of the image of false.

**Proof.** The images must differ. Equality would give equality of the two original points by applying the backward map and cancelling. Of the four possible ordered pairs of outputs, this rules out the two constant pairs. In the two remaining cases the second output is the negation of the first.
-/

theorem grpOpposite (p : Iso Bool Bool) : p.go true = !(p.go false) := by
  have ne : p.go false ≠ p.go true := by
    intro h
    have e : false = true :=
      (p.left false).symm.trans ((congrArg p.back h).trans (p.left true))
    cases e
  cases h : p.go false <;> cases k : p.go true <;>
    first | rfl | exact False.elim (ne (h.trans k.symm))

/-!
**Proposition 26.2 · A complete measurement.** For any Boolean isomorphism p, the candidate selected by its value on false is p.

**Proof.** Compare the forward maps. At false either candidate has just the prescribed value. At true use the preceding lemma and consider the same two possible values at false. The identity candidate sends true to true and the exchanging candidate sends it to false. Extensionality gives equality of the isomorphisms.
-/

theorem grpBitClass (p : Iso Bool Bool) : grpBitLoop (p.go false) = p := by
  apply grpIsoExt
  intro x
  cases x
  · cases p.go false <;> rfl
  · rw [grpOpposite p]
    cases p.go false <;> rfl

/-!
**Exercise 26.3 · Count the loops.** Exhibit an isomorphism from the loop set at Bool in the groupoid of small sets to Bool, whose forward function records the result of transporting false.

**Solution.** Use the indicated observation as the forward map and the candidate selector as the backward map. The classification just proved gives one inverse law. For the other, check the selector on each Boolean. It sends false to the identity and true to the swap, giving back the chosen bit on evaluation.
-/

theorem grpLoopCount :
    ∃ e : Iso (grpSet.Hom Bool Bool) Bool,
      ∀ p, e.go p = grpDecode.act p false := by
  refine ⟨⟨fun p => p.go false, grpBitLoop, grpBitClass, ?_⟩, ?_⟩
  · intro x
    cases x <;> rfl
  · intro p
    rfl

/-!
## Loop multiplication

Traversing the swap twice should give the identity. A more informative statement determines the effect of a composite from the measurements of its factors. The operation on bits is exclusive disjunction, which is true just when its inputs differ.

**Theorem 26.4 · The parity law.** The bit measured on p then q is the exclusive disjunction of the bits measured on p and on q.

**Proof.** Replace p and q by the candidates attached to their measurements. It remains to check four pairs of bits. Two identities keep false, either single swap takes false to true, and two swaps take it back to false. These are precisely the four entries of the required table.
-/

theorem grpParity (p q : Iso Bool Bool) :
    (grpSeq p q).go false = Bool.xor (p.go false) (q.go false) := by
  have h (a b : Bool) :
      (grpSeq (grpBitLoop a) (grpBitLoop b)).go false = Bool.xor a b := by
    cases a <;> cases b <;> rfl
  simpa only [grpBitClass] using h (p.go false) (q.go false)

/-!
**Exercise 26.5 · Pointing removes the ambiguity.** Show that every loop at the Boolean code marked by false is stationary in the groupoid of elements.

**Solution.** Its projection is an isomorphism fixing false by the certificate on the loop. Classification forces this projection to be the identity. Faithfulness of projection then identifies the original arrow with the stationary one.
-/

theorem grpMarkedLoop (p : (grpElements grpDecode).Hom
    ⟨Bool,false⟩ ⟨Bool,false⟩) :
    p = (grpElements grpDecode).unit ⟨Bool,false⟩ := by
  apply Subtype.ext
  have h : p.val.go false = false := p.property
  have k := grpBitClass p.val
  rw [h] at k
  exact k.symm

/-!
## A global obstruction

Even without an empty set among the fibers, a choice may fail to be coherent. Focus on a single code equipped with all its loops. A value chosen there must be invariant under all its symmetries. This obstruction is local to one object and survives any enlargement of the universe that retains those loops and their actions.

**Counterexample 26.6 · No invariant label.** There is no Boolean fixed by every Boolean automorphism.

**Proof.** Use the swap. At false it returns true, and at true it returns false. Both possibilities contradict invariance. No issue about making infinitely many simultaneous choices has arisen.
-/

theorem grpNoLabel : ¬ ∃ b : Bool, ∀ p : Iso Bool Bool, p.go b = b := by
  rintro ⟨b,h⟩
  have k := h grpSwap
  cases b <;> cases k

/-!
**Exercise 26.7 · A precise comparison with native equality.** Show that none of the native equalities from Bool to Bool acts on false as the swap loop does.

**Solution.** The native transport is the identity by Lemma 2.2. Its output on false is false. The groupoid action of the swap on false computes to true. Distinctness follows by discrimination of constructors. There is no contradiction because the two occurrences of transport consume different sorts of input.
-/

theorem grpDifferentInputs (h : Bool = Bool) :
    carry h false ≠ grpDecode.act (a := Bool) (b := Bool) grpSwap false := by
  rw [forget]
  intro k
  cases k

/-!
# 27. Breaking the comparison

Someone offers to verify univalence of a finite example by counting arrows and counting isomorphisms. Even equality of the counts for every pair of objects could miss the obstruction. To see what goes wrong, we keep the groupoid fixed and vary the action. We will also see that either one of the tests from Chapter 22 can hold when the other fails.

## One object is enough

For a small set T take a single object whose arrows are all automorphisms of T. The unit, composition and inverse come from the groupoid of small sets. For simplicity all sets and arrows in this chapter lie at level zero. We may put a different set S at this lone object and ask every loop to act by the identity on S. This is the constant family with trivial action. The two laws hold because identity maps compose to identity maps.
-/

def grpOne (T : Type) : GrpBase.{0,0} Unit where
  Hom _ _ := Iso T T
  unit _ := grpId T
  seq := grpSeq
  inv := grpInv
  start p := (grpIsoLaws p (grpId _) (grpId _)).1
  finish p := (grpIsoLaws p (grpId _) (grpId _)).2.1
  assoc p q r := (grpIsoLaws p q r).2.2
  outBack p := (grpIsoReturns p).1
  backOut p := (grpIsoReturns p).2

def grpTrivial (T S : Type) : GrpFamily (grpOne T) (fun _ => S) where
  act _ x := x
  act_id _ := rfl
  act_seq _ _ _ := rfl

/-!
**Lemma 27.1 · The singleton automorphism.** Every isomorphism from Unit to itself is the identity.

**Proof.** At each input both candidate values lie in the one-element type. They agree by uniqueness of its element. Apply the extensionality of isomorphisms.
-/

theorem grpUnitAuto (p : Iso Unit Unit) : p = grpId Unit := by
  exact grpIsoExt _ _ (fun _ => Subsingleton.elim _ _)

/-!
**Proposition 27.2 · Too few paths.** For the trivial family with T a singleton and S the Booleans, the comparison is faithful and fails to be full.

**Proof.** There is only one automorphism of the singleton, so any two paths agree regardless of what the comparison reports. Fullness would supply a path inducing the Boolean swap. Evaluating the alleged equality of transports on false gives false equal to true, since every path acts by the identity.
-/

theorem grpTooFew :
    grpFaithful (grpTrivial Unit Bool) ∧ ¬ grpFull (grpTrivial Unit Bool) := by
  constructor
  · intro a b p q _
    exact (grpUnitAuto p).trans (grpUnitAuto q).symm
  · intro h
    obtain ⟨p,hp⟩ := h () () grpSwap
    have k : false = true := congrArg (fun e => e.go false) hp
    cases k

/-!
**Exercise 27.3 · Too many paths.** Interchange T and S. Prove fullness and disprove faithfulness.

**Solution.** Every target isomorphism is the identity of the singleton. The identity path on the Boolean side realizes it. But the identity and swap paths on that side induce exactly the same action on the singleton. If faithfulness identified them, evaluation of their own forward functions at false would identify false and true.
-/

theorem grpTooMany :
    grpFull (grpTrivial Bool Unit) ∧ ¬ grpFaithful (grpTrivial Bool Unit) := by
  constructor
  · intro a b e
    exact ⟨grpId Bool, (grpUnitAuto e).symm⟩
  · intro h
    have bad := h () () (grpId Bool) grpSwap rfl
    have k : false = true := congrArg (fun e : Iso Bool Bool => e.go false) bad
    cases k

/-!
## The same cardinality

Take T and S both Boolean. The arrow type and the isomorphism type are now the very same type. Can we simply use the identity isomorphism as in Chapter 23? The requirement on the forward function is the missing check.

**Counterexample 27.4 · Equal sizes, wrong action.** For every pair of objects in this last example there exists an isomorphism from the arrow set to the set of isomorphisms of the fibers. Yet the trivial family is not univalent.

**Proof.** For the first assertion take the identity isomorphism on the Boolean automorphism set. For the second suppose the family were univalent. Fullness would realize the swap. Again its output on false disagrees with the only output of the trivial action.
-/

theorem grpCountTrap :
    (∀ a b, ∃ e : Iso ((grpOne Bool).Hom a b) (Iso Bool Bool),
      ∀ p, e.go p = p) ∧ ¬ grpUnivalent (grpTrivial Bool Bool) := by
  constructor
  · intro a b
    exact ⟨grpId _, fun _ => rfl⟩
  · intro h
    obtain ⟨p,hp⟩ := grpOnto _ h () () grpSwap
    have k : false = true := congrArg (fun e => e.go false) hp
    cases k

/-!
There is another action of these very same paths on these very same fibers. Evaluate an automorphism on its input. On a composite, this evaluates the first map and then the second, as required.
-/

def grpEvaluate (T : Type) : GrpFamily (grpOne T) (fun _ => T) where
  act p x := p.go x
  act_id _ := rfl
  act_seq _ _ _ := rfl

/-!
**Theorem 27.5 · Repair by evaluation.** For every T, the family with the evaluation action is univalent.

**Proof.** Take the identity isomorphism on the automorphism set. Its forward function agrees with the transport comparison because evaluating the action gives precisely the forward map of the arrow. Extensionality of isomorphisms and then function extensionality verify that agreement.
-/

theorem grpEvaluationWorks (T : Type) : grpUnivalent (grpEvaluate T) := by
  intro a b
  exact ⟨grpId _, funext (fun _ => grpIsoExt _ _ (fun _ => rfl))⟩

/-!
**Exercise 27.6 · Detect the change by sections.** Give a coherent section for the trivial Boolean family and prove that the evaluation family on the same base has none.

**Solution.** Choose false everywhere for the trivial action. Every transport leaves this choice unchanged. A section for evaluation would select a Boolean at the unique object. Coherence around each loop would fix this Boolean under every automorphism, contradicting Counterexample 26.6. Thus the change in the comparison is visible to a question involving only sections.
-/

theorem grpSectionTest :
    (∃ s : Unit → Bool, grpCoherent (grpTrivial Bool Bool) s) ∧
    ¬ ∃ s : Unit → Bool, grpCoherent (grpEvaluate Bool) s := by
  constructor
  · exact ⟨fun _ => false, fun _ => rfl⟩
  · rintro ⟨s,h⟩
    exact grpNoLabel ⟨s (), fun p => h (a := ()) (b := ()) p⟩

/-!
# 28. Descent from a single fiber

A curator receives one labeled specimen from a collection known to be connected by isomorphisms. She wants to label every specimen by copying the given label along a chosen isomorphism. The procedure has to give the same label to a specimen however we reach it. In a groupoid the entire obstruction is visible by inspecting the specimen already in hand.

## A pointed connected base

Choose a base object i. A groupoid is connected from i if for every j there exists an arrow from i to j. We work first with a stronger input in Lean, a specified collection r of such arrows. No normalization is required at i. In particular r at i may be a loop that moves some labels. In the absence of specified routes, classical choice can extract them from a proof of connectedness. We will see why the resulting coherent section, when it exists, is independent of any such choices.

Call a label x invariant at i if every loop there fixes it. A route system sends x to a tentative value at each j. The hypothesis on x will be used only at i. This is a descent problem in the elementary sense of reconstructing global data from local data satisfying compatibility conditions.
-/

def grpFixed (F : GrpFamily G E) (i : O) (x : E i) : Prop :=
  ∀ p : G.Hom i i, F.act p x = x

def grpExtend (F : GrpFamily G E) (r : ∀ j, G.Hom i j)
    (x : E i) (j : O) := F.act (r j) x

/-!
**Lemma 28.1 · The necessary condition.** Evaluation of a coherent section at any i is an invariant element of the fiber at i.

**Proof.** Apply the coherence equation to an arbitrary loop at i. Its starting and ending values are both the section at i, giving exactly the fixed point equation.
-/

theorem grpEvalFixed (F : GrpFamily G E) (s : ∀ a, E a)
    (hs : grpCoherent F s) (i : O) : grpFixed F i (s i) := by
  intro p
  exact hs p

/-!
**Exercise 28.2 · Independence of choices.** Given two route systems from i and an invariant x, show that the two extensions are equal as functions.

**Solution.** At each j, take the first route out and the second route back. This gives a loop at i. Invariance of x under that loop implies equality of the transported values by the difference loop theorem. Apply function extensionality.
-/

theorem grpRouteChoices (F : GrpFamily G E) (r t : ∀ j, G.Hom i j)
    (x : E i) (hx : grpFixed F i x) :
    grpExtend F r x = grpExtend F t x := by
  funext j
  exact (grpDifference F (r j) (t j) x).mpr (hx _)

/-!
**Proposition 28.3 · The sufficient condition.** Given routes from i to every object, the extension of an invariant label is a coherent section taking that label at i.

**Proof.** For an arrow p from a to b, compare taking the chosen route to a followed by p with taking the chosen route straight to b. The difference loop is based at i, so it fixes the given label. This gives the coherence equation on expanding the action of the composite. At i itself the chosen route is a loop and the label is invariant under it as well.
-/

theorem grpGlue (F : GrpFamily G E) (r : ∀ j, G.Hom i j)
    (x : E i) (hx : grpFixed F i x) :
    grpCoherent F (grpExtend F r x) ∧ grpExtend F r x i = x := by
  refine ⟨?_, hx (r i)⟩
  intro a b p
  unfold grpExtend
  rw [← F.act_seq]
  exact (grpDifference F _ _ x).mpr (hx _)

/-!
**Lemma 28.4 · Reconstruct a section.** Evaluating a coherent section at the base and extending along any given routes from the base returns the original section.

**Proof.** At j apply coherence of the section to the particular arrow from i to j that was used for the extension. Function extensionality then gives equality of sections.
-/

theorem grpReglue (F : GrpFamily G E) (r : ∀ j, G.Hom i j)
    (s : ∀ a, E a) (hs : grpCoherent F s) : grpExtend F r (s i) = s := by
  funext j
  exact hs (r j)

/-!
## The classification

The two constructions are inverse. When we package this as an isomorphism, one size issue returns. The collection of sections is a dependent function type over all the objects. It may live in a higher universe than a single fiber. For the following Lean statement we therefore take fibers and objects in the same universe. The previous four results impose no such restriction.

**Theorem 28.5 · Descent along a connected groupoid.** Given routes from a fixed base to all objects, evaluation at the base is an isomorphism between the set of coherent sections and the set of invariant elements in the base fiber, under the size convention just stated.

**Proof.** Map each section to its value at i with the certificate of Lemma 28.1. Send each invariant element to its extension with the coherence proof of Proposition 28.3. Reconstructing a section returns it by Lemma 28.4. Evaluating an extension gives the specified invariant element by the other half of Proposition 28.3. Subtype extensionality removes the proof fields in both identities.
-/

theorem grpDescent {B : O → Type gv} (F : GrpFamily G B)
    (r : ∀ j, G.Hom i j) :
    ∃ e : Iso {s : ∀ a, B a // grpCoherent F s}
      {x : B i // grpFixed F i x}, ∀ s, (e.go s).val = s.val i := by
  refine ⟨⟨fun s => ⟨s.val i, grpEvalFixed F _ s.property i⟩,
    fun x => ⟨grpExtend F r x.val, (grpGlue F r _ x.property).1⟩,
    ?_, ?_⟩, fun _ => rfl⟩
  · intro s
    exact Subtype.ext (grpReglue F r s.val s.property)
  · intro x
    exact Subtype.ext (grpGlue F r x.val x.property).2

/-!
**Exercise 28.6 · Moving the test.** If x is fixed by every loop at i, show that its transport along any p from i to j is fixed by every loop at j. Avoid choosing routes to the other objects.

**Solution.** A loop q at j can be tested by going out along p, performing q and coming back by the inverse of p. Invariance at i fixes the starting label under this loop. Compare the two routes p then q and p by the difference loop theorem. Their actions agree on x, which is exactly the required fixed point equation after expanding the composite.
-/

theorem grpShiftFixed (F : GrpFamily G E) (p : G.Hom i j)
    (x : E i) (hx : grpFixed F i x) : grpFixed F j (F.act p x) := by
  intro q
  rw [← F.act_seq]
  exact (grpDifference F _ _ x).mpr (hx _)

/-!
**Exercise 28.7 · Intertwiners.** Suppose two natural transformations from F to H agree on the entire fiber at i. Given routes from i to every object, prove they agree everywhere. Explain why comparing their values only at the invariant elements of that fiber would leave a gap.

**Solution.** Given a point y over j, bring it back along the chosen route to obtain x over i. Transport of x recovers y by the inverse law. At this transported point naturality reduces both evaluations to transport of values at x, where they agree. Since x could be moved by loops, information about invariant elements alone cannot justify the argument.
-/

theorem grpDetermine (F : GrpFamily G E) (H : GrpFamily G D)
    (r : ∀ j, G.Hom i j) (f g : ∀ j, E j → D j)
    (hf : grpNatural F H f) (hg : grpNatural F H g)
    (h : ∀ x, f i x = g i x) : f = g := by
  funext j y
  let x := F.act (G.inv (r j)) y
  have e : F.act (r j) x = y := grpActRecover F (r j) y
  rw [← e, hf (r j) x, hg (r j) x, h]

/-!
## What the construction establishes

We began with a groupoid and required strict laws on its arrows. Set-valued actions then explained how path information moves elements. A particular action, decoding small sets, made the canonical comparison invertible. The groupoid of diaries explained why induction with varying endpoint can coexist with observable loops. The descent theorem now gives a method for using those loops to classify sections.

The restriction to sets in the fibers has mattered at almost every step. For instance, in Chapter 24 we identified two arrows over one route simply because their point certificates were proofs in Prop. At a higher dimension those certificates can themselves have nontrivial symmetries. An interpretation at that dimension must retain them and explain how they compose. The calculation of Boolean loops supplies a test for any proposed extension, but passing that test alone would leave the higher laws entirely open.
-/

/-!
# 29. The commuting square determines transport

A calibration table replaces each reading of an instrument by a new label. Suppose the instrument updates its reading every second according to a function f. A manual for the recalibrated instrument must say what happens to a new label y at the next tick. There is only one possible answer if decoding a label recovers the old reading exactly. Decode y, update by f, then encode the result. This operation on functions is called conjugation.

The square in the title has f on top, the new update g below, and the same encoding e on both vertical edges. Its two routes say to update then encode, or to encode then update. Commutativity means that these recipes agree on every old reading. A useful test for a proposed transport rule is to ask whether its equality to a target structure is equivalent to such a preservation condition.

**Figure 29 · Conjugation.** Starting at x in the upper copy of U, both routes must finish at the same point in the lower copy of V.

## A calculus of relabelings

We need actual composites of isomorphisms, since we will send data along them. The composite here reads in travel order. The inverse laws in its definition cancel the inner pair of functions first. We write a reversible change of labels using the record Iso from Chapter 2. All equalities within the following Lean calculations are ordinary equalities of data or proofs.
-/

def strId (U : Type u) : Iso U U :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def strRev (e : Iso U V) : Iso V U :=
  ⟨e.back, e.go, e.right, e.left⟩

def strThen (e : Iso U V) (d : Iso V W) : Iso U W :=
  ⟨fun x => d.go (e.go x), fun z => e.back (d.back z),
   fun x => by rw [d.left, e.left],
   fun z => by rw [e.right, d.right]⟩

def strConj (e : Iso U V) (f : U → U) (y : V) : V :=
  e.go (f (e.back y))

/-!
**Lemma 29.1 · Cancellation.** For a relabeling e and old readings x and y, equality of their new labels is equivalent to equality of the readings.

**Proof.** Apply the decoder to the equality of labels. The left inverse law recovers both readings. In the other direction apply the encoder to the equality of readings.
-/

theorem strCancel (e : Iso U V) (x y : U) :
    e.go x = e.go y ↔ x = y := by
  constructor
  · intro h
    exact (e.left x).symm.trans ((congrArg e.back h).trans (e.left y))
  · exact congrArg e.go

/-!
**Lemma 29.2 · The encoder determines the record.** Two isomorphisms from U to V whose forward functions agree at every input are equal.

**Proof.** Call the records e and d. To compare their decoders at y, encode both answers using e. The first gives y by cancellation. For the second use agreement with d at the reading returned by the decoder of d, then cancel. Lemma 29.1 gives equality before encoding. Function extensionality now identifies each pair of function fields. The two inverse laws are proofs of propositions, so the records agree.
-/

theorem strIsoExt (e d : Iso U V) (h : ∀ x, e.go x = d.go x) :
    e = d := by
  have k : e.back = d.back := by
    funext y
    apply (strCancel e _ _).mp
    rw [e.right, h, d.right]
  have l : e.go = d.go := funext h
  cases e
  cases d
  simp only at k l
  cases l
  cases k
  rfl

/-!
## Deriving the formula

**Theorem 29.3 · The square criterion.** Conjugating f by e gives g exactly when encoding after f agrees at every reading with applying g after encoding.

**Proof.** Substitute the proposed conjugate for g and evaluate at the encoding of x. Decoding cancels encoding. Conversely evaluate the square at the decoding of an arbitrary y. On the right the encoder cancels the decoder, giving g at y. The left side already is the conjugate at y. Function extensionality finishes the argument.
-/

theorem strSquare (e : Iso U V) (f : U → U) (g : V → V) :
    strConj e f = g ↔ ∀ x, e.go (f x) = g (e.go x) := by
  constructor
  · rintro rfl x
    unfold strConj
    rw [e.left]
  · intro h
    funext y
    unfold strConj
    rw [h, e.right]

/-!
The first direction explains why the proposed rule works. The second is a uniqueness argument. A failed attempt that used only an injective encoder would stall at the arbitrary y. For instance a one-point subinstrument at a fixed reading cannot predict an update at another reading.

**Exercise 29.4 · A missing label.** Use the constant function from the one-element type Unit to false. Give two distinct updates on Bool that both commute across this function with the identity update on Unit.

**Solution.** Use the identity and the constant false update. Both fix false, so both squares close. At true the two updates return distinct constructors.
-/

theorem strMissingLabel :
    ∃ g h : Bool → Bool, g ≠ h ∧
      ∀ x : Unit, let k := fun _ : Unit => false
                  k (id x) = g (k x) ∧ k (id x) = h (k x) := by
  refine ⟨id, fun _ => false, ?_, fun _ => ⟨rfl, rfl⟩⟩
  intro eq
  have ht : true = false := congrFun eq true
  cases ht

/-!
**Proposition 29.5 · Changing scales twice.** Conjugation by a composite agrees with successive conjugations in travel order.

**Proof.** From a final reading first undo the second change and then the first. Apply the original update once and perform the two encodings in forward order. Expanding either side gives exactly this expression, even before appealing to the inverse laws.
-/

theorem strScale (e : Iso U V) (d : Iso V W) (f : U → U) :
    strConj (strThen e d) f = strConj d (strConj e f) := by
  rfl

/-!
**Exercise 29.6 · A change of units for an entire library.** Construct an isomorphism from the type of all updates on U to the type of all updates on V whose forward map is conjugation by e.

**Solution.** Send a new update back by conjugation with the reversed relabeling. At x in U the composite places a decoder after an encoder both outside the original update and inside its argument. Cancel twice. The other composite uses the right inverse law twice in the same two positions.
-/

theorem strLibrary (e : Iso U V) :
    ∃ a : Iso (U → U) (V → V), a.go = strConj e := by
  refine ⟨⟨strConj e, strConj (strRev e), ?_, ?_⟩, rfl⟩
  · intro f
    funext x
    simp only [strConj, strRev, e.left]
  · intro g
    funext y
    simp only [strConj, strRev, e.right]

/-!
## Detecting an invariant

A fixed point can be recognized from the behavior of the instrument. Its numeral may change under calibration. Its defining equation can be tested on either scale.

**Theorem 29.7 · Fixed points correspond.** When the square of f and g commutes over a relabeling e, the two subtypes of fixed points are isomorphic via the given encoder.

**Proof.** For a fixed x, read the square backwards and substitute the fixed point equation. For a fixed y, encode the claim that its decoding is fixed. The square, the right inverse law and the equation for y prove the encoded claim. Cancel by Lemma 29.1. The composites return their input coordinates, which determines equality in both subtypes.
-/

theorem strFixed (e : Iso U V) (f : U → U) (g : V → V)
    (h : ∀ x, e.go (f x) = g (e.go x)) :
    ∃ a : Iso {x // f x = x} {y // g y = y},
      ∀ x, (a.go x).val = e.go x.val := by
  let l (x : {x // f x = x}) : {y // g y = y} :=
    ⟨e.go x.val, (h x.val).symm.trans (congrArg e.go x.property)⟩
  let r (y : {y // g y = y}) : {x // f x = x} :=
    ⟨e.back y.val, by
      apply (strCancel e _ _).mp
      rw [h, e.right, y.property]⟩
  exact ⟨⟨l, r, fun x => Subtype.ext (e.left x.val),
    fun y => Subtype.ext (e.right y.val)⟩, fun _ => rfl⟩

/-!
# 30. Binary operations and their laws

The next calibration problem concerns a table with a row, a column and an entry. Under a change of labels the rows and columns both move. The entries also move. Consider a table in which the entry always equals the row label. Exchanging the names of the two elements gives exactly the same rule. Exchanging only the row and column labels without changing the entries produces the opposite value in each cell of the Boolean table.

An algebraic signature specifies the operations to be provided. A magma has one binary operation and no laws. A semigroup asks in addition for associativity. We will see why transporting a semigroup takes essentially the same work as transporting its table. We will also see what changes when an extra field stores an element.

## How to read the new table

In the definition of strTable both argument positions are decoded. This is an instance of contravariance in the inputs of a function type. The result position is covariant and uses the encoder. For readability the preservation condition has its own name.
-/

def strTable (e : Iso U V) (m : U → U → U) (y z : V) : V :=
  e.go (m (e.back y) (e.back z))

def strPres (k : U → V) (m : U → U → U) (n : V → V → V) : Prop :=
  ∀ a b, k (m a b) = n (k a) (k b)

def strAssoc (m : U → U → U) : Prop :=
  ∀ a b c, m (m a b) c = m a (m b c)

def strUnit (m : U → U → U) (a : U) : Prop :=
  (∀ x, m a x = x) ∧ (∀ x, m x a = x)

/-!
**Theorem 30.1 · The table criterion.** The table transported from m along e is n exactly when the encoder preserves the operation.

**Proof.** Substitute the transported table on the right of the preservation equation. At encoded inputs both decoders cancel. Conversely apply preservation to the pair of decoded row and column labels. Cancel both encoders against the decoders and apply extensionality in the two arguments.
-/

theorem strTableTest (e : Iso U V) (m : U → U → U)
    (n : V → V → V) : strTable e m = n ↔ strPres e.go m n := by
  constructor
  · rintro rfl a b
    simp only [strTable, e.left]
  · intro h
    funext y z
    unfold strTable
    rw [h, e.right, e.right]

/-!
**Exercise 30.2 · Recover the decoder law.** If the encoder e preserves m and n, prove that the decoder preserves n and m.

**Solution.** At arbitrary new labels y and z, replace n by the transported table using Theorem 30.1. Decoding its entry cancels the outer encoding and leaves m applied to the decoded labels.
-/

theorem strDecoder (e : Iso U V) (m : U → U → U)
    (n : V → V → V) (h : strPres e.go m n) :
    strPres e.back n m := by
  rw [← (strTableTest e m n).mpr h]
  intro y z
  unfold strTable
  rw [e.left]

/-!
## Equations as certificates

Associativity quantifies over three arbitrary labels. There are two good strategies for moving such a statement. One can choose old names for all three labels and repeatedly expand the new table. Alternatively one can compare the final values by applying the decoder to both. The latter method avoids a large expression containing nested round trips.

**Proposition 30.3 · Associativity descends along a relabeling.** If e preserves m and n and m is associative, then n is associative.

**Proof.** Apply injectivity of the decoder to reduce equality of the two bracketings to equality after decoding. Move the decoder through each product using Exercise 30.2. The result is exactly associativity of m on the three decoded elements.
-/

theorem strRebracket (e : Iso U V) (m : U → U → U)
    (n : V → V → V) (h : strPres e.go m n) (a : strAssoc m) :
    strAssoc n := by
  have k := strDecoder e m n h
  intro x y z
  apply (strCancel (strRev e) _ _).mp
  change e.back (n (n x y) z) = e.back (n x (n y z))
  rw [k, k, k, k]
  exact a _ _ _

/-!
A semigroup structure on a fixed carrier will now be a subtype of tables. Its second field can be used repeatedly to rebracket products. Two certificates for the same table are equal by proof irrelevance in Lean. In the corresponding argument for sets in univalent foundations the equalities of elements are propositions, and products of propositions are propositions by function extensionality. It would be a different problem to store particular paths of associativity in a higher type.
-/

def strSemi (U : Type u) := {m : U → U → U // strAssoc m}

def strCarrySemi (e : Iso U V) (s : strSemi U) : strSemi V :=
  ⟨strTable e s.val, strRebracket e _ _
    ((strTableTest e s.val _).mp rfl) s.property⟩

/-!
**Theorem 30.4 · Equality of transported semigroups.** Transport of a semigroup s along e gives t if and only if the encoder preserves the underlying products.

**Proof.** Project a proposed equality to the tables and use Theorem 30.1. In the other direction turn preservation into equality of tables and apply subtype extensionality. No comparison of the particular proofs of associativity enters the test.
-/

theorem strSemiTest (e : Iso U V) (s : strSemi U) (t : strSemi V) :
    strCarrySemi e s = t ↔ strPres e.go s.val t.val := by
  rw [← strTableTest]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-!
## Choosing an element

A distinguished element usually adds a new preservation equation. An identity element of a semigroup offers a subtle exception. The following proofs isolate the effect of its defining law from the effect of naming the element.

**Lemma 30.5 · Uniqueness of the unit.** Two elements a and b satisfying both unit laws for a single binary operation are equal, even without associativity.

**Proof.** Evaluate the single entry in row a and column b. Since b is a right unit the entry is a. Since a is a left unit the same entry is b.
-/

theorem strOneUnit (m : U → U → U) (a b : U)
    (ha : strUnit m a) (hb : strUnit m b) : a = b := by
  exact (hb.2 a).symm.trans (ha.1 b)

/-!
**Exercise 30.6 · Is a unitality condition necessary?** Let e be an isomorphism of carriers preserving m and n. If a and b are their respective units, show that e sends a to b.

**Solution.** Establish that the image of a is a unit. Given y, write it as the encoding of its decoding. In each product involving the image of a, use preservation in reverse and then the corresponding unit law for m. Both products give y. Compare units by Lemma 30.5.
-/

theorem strUnitImage (e : Iso U V) (m : U → U → U)
    (n : V → V → V) (h : strPres e.go m n)
    (a : U) (b : V) (ha : strUnit m a) (hb : strUnit n b) :
    e.go a = b := by
  apply strOneUnit n _ b _ hb
  constructor
  · intro y
    rw [← e.right y, ← h, ha.1]
  · intro y
    rw [← e.right y, ← h, ha.2]

/-!
**Counterexample 30.7 · A multiplicative map can miss the unit.** There is a multiplicative map from a one-element semigroup with unit to a Boolean semigroup with unit that fails to preserve the unit.

**Proof.** Give Unit the constant product with its only possible value. Use conjunction on Bool. Associativity follows by considering the first Boolean. The units are the sole element and true. Send the sole element to false. Its square is false, which proves multiplicativity, yet it differs from true. In Exercise 30.6 a preimage was needed for every y.
-/

theorem strNonunital :
    ∃ (m : Unit → Unit → Unit) (n : Bool → Bool → Bool)
      (k : Unit → Bool), strAssoc m ∧ strAssoc n ∧ strUnit m () ∧
      strUnit n true ∧ strPres k m n ∧ k () ≠ true := by
  refine ⟨fun _ _ => (), Bool.and, fun _ => false, fun _ _ _ => rfl,
    ?_, ⟨fun _ => rfl, fun _ => rfl⟩, ?_, fun _ _ => rfl, by decide⟩
  · intro a b c
    cases a <;> rfl
  · constructor <;> intro x <;> cases x <;> rfl

/-!
# 31. Structures over a changing carrier

For a fixed set X let S of X be the set of possible structures on X. This set can be large even for a small X. On the empty carrier there is one binary operation, since the domain of that operation is empty, and there is no chosen point. On a two-element carrier a point can be chosen in two ways and the four entries of a binary table can be filled independently in sixteen ways. The assignment S controls what counts as a choice.

We also want to know how a choice travels. Picture the groupoid of carriers with an extra set above each object. Over an arrow e the elements of the source set are sent to those of the target set. The trivial arrow must leave every choice in place. Moving across a composite must give the same answer as successive moves. These equations are the functor laws for an action on sets.

## An action with two laws

We work in one universe of carriers, with a separately specified level for the sets of choices. The law called comp uses the order of strThen. We keep the chosen action explicit since a single assignment of sets could admit different actions.
-/

structure strAction (S : Type u → Type v) where
  send : {X Y : Type u} → Iso X Y → S X → S Y
  unit : ∀ {X} (s : S X), send (strId X) s = s
  comp : ∀ {X Y Z} (e : Iso X Y) (d : Iso Y Z) (s : S X),
    send (strThen e d) s = send d (send e s)

/-!
**Proposition 31.1 · Round trips of carriers.** Composing e with its reverse in either order gives the identity relabeling of the appropriate carrier.

**Proof.** By Lemma 29.2 it is enough to inspect the forward maps. These two comparisons with the identity function are precisely the left and right inverse laws.
-/

theorem strRoundTrips (e : Iso U V) :
    strThen e (strRev e) = strId U ∧
    strThen (strRev e) e = strId V := by
  exact ⟨strIsoExt _ _ e.left, strIsoExt _ _ e.right⟩

/-!
**Theorem 31.2 · Choices also travel reversibly.** An action sends every relabeling e to an isomorphism of sets of choices, with inverse given by its action on the reverse of e.

**Proof.** For a choice on U, combine the two actions into the action of the composite. The first round trip is the identity relabeling, whose action fixes the choice by the unit law. For a choice on V combine the actions in the opposite order and use the second round trip.
-/

theorem strActionIso {S : Type u → Type v} (a : strAction S)
    (e : Iso U V) :
    ∃ k : Iso (S U) (S V), k.go = a.send e ∧
      k.back = a.send (strRev e) := by
  refine ⟨⟨a.send e, a.send (strRev e), ?_, ?_⟩, rfl, rfl⟩
  · intro s
    rw [← a.comp, (strRoundTrips e).1, a.unit]
  · intro t
    rw [← a.comp, (strRoundTrips e).2, a.unit]

/-!
**Exercise 31.3 · Two independent fields.** Given actions on S and T, construct an action on pairs of choices whose projections are the two prescribed actions.

**Solution.** Apply the two actions componentwise. At an identity, both components reduce to the original projections by their respective unit laws. At a composite, use the composition law separately in each component. Equality of both projections proves equality of pairs. The defining formula has the required projections by reduction.
-/

theorem strProduct {S T : Type u → Type v}
    (a : strAction S) (b : strAction T) :
    ∃ c : strAction (fun X => S X × T X),
      ∀ {X Y} (e : Iso X Y) p, c.send e p =
        (a.send e p.1, b.send e p.2) := by
  refine ⟨⟨fun e p => (a.send e p.1, b.send e p.2), ?_, ?_⟩,
    fun _ _ => rfl⟩
  · intro X p
    exact Prod.ext (a.unit p.1) (b.unit p.2)
  · intro X Y Z e d p
    exact Prod.ext (a.comp e d p.1) (b.comp e d p.2)

/-!
## Passing from fibers to a total space

A structured object consists of a carrier U together with s in S of U. A displayed arrow over e from s to t is the equation saying that e sends s to t. A total arrow records both e and that equation. The two pieces play different roles. The equation can be forgotten once it has been checked if all we need is to compare two arrows with the same underlying isomorphism. Forgetting the isomorphism can discard information.

We define the arrow type between specified structured objects as a subtype. Its endpoints are implicit in the surrounding variables.
-/

def strArrow {S : Type u → Type v} (a : strAction S)
    (s : S U) (t : S V) := {e : Iso U V // a.send e s = t}

/-!
**Proposition 31.4 · Lifting an itinerary.** Given a total arrow from s to t and one from t to r, there is a unique total arrow from s to r over the specified composite.

**Proof.** The action on the composite first sends s to t and then t to r, which gives the necessary equation. Two elements of the arrow subtype over this same composite have equal first projections. The remaining fields are proofs of one proposition and subtype extensionality applies.
-/

theorem strLiftComp {S : Type u → Type v} (a : strAction S)
    {s : S U} {t : S V} {r : S W}
    (p : strArrow a s t) (q : strArrow a t r) :
    ∃ z : strArrow a s r, z.val = strThen p.val q.val ∧
      ∀ w : strArrow a s r, w.val = strThen p.val q.val → w = z := by
  have h : a.send (strThen p.val q.val) s = r := by
    rw [a.comp, p.property, q.property]
  exact ⟨⟨_, h⟩, rfl, fun _ hw => Subtype.ext hw⟩

/-!
**Exercise 31.5 · Reversing a total arrow.** Show that a relabeling sends s to t if and only if its reverse sends t to s.

**Solution.** Substitute the given equation in the desired result. Each direction now asks that action on a round trip return the original choice. Combine the actions, apply the appropriate half of Proposition 31.1 and use the unit law.
-/

theorem strReverseTest {S : Type u → Type v} (a : strAction S)
    (e : Iso U V) (s : S U) (t : S V) :
    a.send e s = t ↔ a.send (strRev e) t = s := by
  constructor
  · intro h
    rw [← h, ← a.comp, (strRoundTrips e).1, a.unit]
  · intro h
    rw [← h, ← a.comp, (strRoundTrips e).2, a.unit]

/-!
The identity arrow at s uses the unit law. The formulas above supply composition and inversion. To verify the groupoid equations one can project them to the carriers. For instance, both ways of composing three arrows have forward map obtained by applying the same three functions in order. Lemma 29.2 identifies the underlying records, and subtype extensionality identifies their lifts.

## A descent question

Suppose a colleague sends a structure s together with a promise that the two carriers are isomorphic. Can we reconstruct the target structure independently of the relabeling? The obstruction lies entirely at the source. The next argument compares two possible routes by walking out along one route and back along the other.

**Theorem 31.6 · Independence of the chosen route.** Fix one relabeling e from U to V. All relabelings from U to V send s to the same choice as e exactly when every automorphism of U fixes s.

**Proof.** Suppose all routes agree. Given an automorphism k, compare e with the route k followed by e. By the composition law their agreement says that sending the moved and original choices along e gives equal answers. The action on e is injective by Theorem 31.2. Conversely, given d from U to V, the route d followed by the reverse of e fixes s by assumption. Its action is the reverse action of e applied to the result along d. Exercise 31.5 now identifies the results along e and d.
-/

theorem strDescent {S : Type u → Type v} (a : strAction S)
    (e : Iso U V) (s : S U) :
    (∀ d : Iso U V, a.send d s = a.send e s) ↔
      ∀ k : Iso U U, a.send k s = s := by
  constructor
  · intro h k
    obtain ⟨l, hl, _⟩ := strActionIso a e
    apply (strCancel l _ _).mp
    rw [hl, ← a.comp]
    exact h _
  · intro h d
    symm
    apply (strReverseTest a e s _).mpr
    rw [← a.comp]
    exact h _

/-!
The fixed e ensures that the set of available routes is inhabited. The theorem compares their answers. It supplies no operation for extracting an isomorphism from a mere assertion of existence. Later, in the classification of clocks, we will make equally careful provision for the data needed to produce a map.
-/

/-!
# 32. The structure identity principle

We can now phrase a local version of the structure identity principle. Start with two carriers U and V and a type P of paths between them. Each path has an underlying relabeling. Suppose the map taking paths to relabelings is an isomorphism b. In the groupoid of sets one can take P to be the arrows between these two sets and b the identity on isomorphisms. We keep b explicit to see which step would fail without univalence.

A path of structured objects has a base path p and a witness that transport of the source structure along p gives the target structure. This is the description obtained by decomposing a path of dependent pairs. In the action model of Chapter 31 the transport is the action of the relabeling associated with p. The second ingredient of the principle is a mathematical description of when that action sends s to t.

For a magma the mathematical description is the homomorphism equation. For a pair of independent structures one asks for preservation of each field. We shall allow an arbitrary proposition R about a relabeling, provided its truth is equivalent to the transport equation for that relabeling.

## The restriction argument

**Figure 32 · Restricting a comparison.** Commutativity says that forgetting the certificate after restriction gives the original comparison on the underlying path.

Draw the path comparison along the bottom of a square. Above its source place the subtype of paths satisfying a condition A, and above its target place the subtype of relabelings satisfying B. Both vertical maps forget a certificate. To complete the square, send a certified path to its image with a new certificate. Proving that this operation has an inverse requires one more step than mere preservation.

**Lemma 32.1 · Restricting an isomorphism.** Let b be an isomorphism from P to Q. Suppose A holds at p exactly when B holds at the image of p. There is an isomorphism between the two subtypes whose forward map projects to b.

**Proof.** On the forward trip use the implication from A to B. To come back from q satisfying B, use the backward map and prove A at its result. By the reverse implication this reduces to B at the forward image of the backward image, which is B at q. The inverse equations of b then prove both composites equal to the corresponding identities by subtype extensionality.
-/

theorem strRestrict {P Q : Type u} (b : Iso P Q) (L : P → Prop)
    (R : Q → Prop) (h : ∀ p, L p ↔ R (b.go p)) :
    ∃ c : Iso {p // L p} {q // R q}, ∀ p, (c.go p).val = b.go p.val := by
  let f (p : {p // L p}) : {q // R q} :=
    ⟨b.go p.val, (h p.val).mp p.property⟩
  let g (q : {q // R q}) : {p // L p} :=
    ⟨b.back q.val, (h _).mpr (by rw [b.right]; exact q.property)⟩
  exact ⟨⟨f, g, fun p => Subtype.ext (b.left p.val),
    fun q => Subtype.ext (b.right q.val)⟩, fun _ => rfl⟩

/-!
**Exercise 32.2 · Why reflection?** Even for the identity on Unit, show that forward preservation alone need not give an isomorphism between the certified types.

**Solution.** Let the source condition be false everywhere and the target condition true everywhere. Preservation follows from the impossible source condition. But the backward map of any isomorphism would send the certified target point to an element of the empty source subtype. Its certificate gives a contradiction.
-/

theorem strOnlyForward :
    ∃ L R : Unit → Prop, (∀ x, L x → R (id x)) ∧
      ¬ Nonempty (Iso {x // L x} {y // R y}) := by
  refine ⟨fun _ => False, fun _ => True, fun _ _ => trivial, ?_⟩
  rintro ⟨b⟩
  exact (b.back ⟨(), trivial⟩).property

/-!
## The comparison itself

The code for structured paths is a subtype of P. In particular a path is retained even when checking the condition involves only a proposition. This is what allows the comparison to keep track of distinct automorphisms.
-/

def strPath {P : Type u} {S : Type u → Type v}
    (b : Iso P (Iso U V)) (a : strAction S) (s : S U) (t : S V) :=
  {p : P // a.send (b.go p) s = t}

/-!
**Theorem 32.3 · Structure identity for a set-valued action.** Let b identify a path type P with the isomorphisms from U to V. Suppose R on these isomorphisms characterizes exactly when the action sends s to t. Structured paths are isomorphic to the type of relabelings satisfying R. The forward comparison sends each path to its specified underlying relabeling.

**Proof.** Restrict b by Lemma 32.1. Take the source condition to be the transport equation for the relabeling of the path and the target condition to be R. The comparison of the two conditions at a path is the assumed characterization applied to its relabeling. The projection equation is part of the conclusion of that lemma.
-/

theorem strPrinciple {P : Type u} {S : Type u → Type v}
    (b : Iso P (Iso U V)) (a : strAction S) (s : S U) (t : S V)
    (R : Iso U V → Prop) (h : ∀ e, a.send e s = t ↔ R e) :
    ∃ c : Iso (strPath b a s t) {e // R e},
      ∀ p, (c.go p).val = b.go p.val := by
  exact strRestrict b (fun p => a.send (b.go p) s = t) R
    (fun p => h (b.go p))

/-!
This statement is conditional and local to a pair of carriers. It does not construct a universe, equip an arbitrary family of codes with path composition, or establish that the native equality of Lean is univalent. For a univalent universe of sets the base comparison comes from univalence, and path induction identifies transport with the specified action when its computation at reflexivity is the identity. In the groupoid calculation those choices are explicit. For a higher structure, where preservation can itself have different witnesses, Lemma 32.1 would have to be replaced by an equivalence of dependent sums with equivalences on their fibers.

## An application with a law

To use the principle for semigroups we still need the two action laws. They can be verified directly from the arrangement of row, column and entry labels. Associativity enters once in the construction of strCarrySemi and drops out of the action laws.

**Proposition 32.4 · Semigroup transport acts.** There is an action on semigroup structures whose transport along e is precisely strCarrySemi.

**Proof.** Use the given operation on structures. For the identity relabeling the table reduces to the old table. For a composite both tables decode each argument twice in reverse order and encode the output twice in forward order. These formulas coincide by reduction. Subtype extensionality then proves the two action laws.
-/

theorem strSemiAction :
    ∃ a : strAction (fun X : Type u => strSemi X),
      ∀ {X Y} (e : Iso X Y) s, a.send e s = strCarrySemi e s := by
  refine ⟨⟨fun e s => strCarrySemi e s, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro X s
    apply Subtype.ext
    rfl
  · intro X Y Z e d s
    apply Subtype.ext
    rfl

/-!
**Corollary 32.5 · Semigroup paths.** Given a comparison b as in Theorem 32.3 and semigroups s and t, paths certified by semigroup transport are isomorphic to multiplicative relabelings. The comparison projects to b.

**Proof.** Obtain the action of Proposition 32.4. Its equation for sending s to t agrees with the semigroup transport equation. By Theorem 30.4 that equation is precisely multiplicativity. Apply Theorem 32.3. Expanding the path subtype gives the stated version in terms of the explicit operation strCarrySemi.
-/

theorem strSemiPaths {P : Type u} (b : Iso P (Iso U V))
    (s : strSemi U) (t : strSemi V) :
    ∃ c : Iso {p : P // strCarrySemi (b.go p) s = t}
      {e : Iso U V // strPres e.go s.val t.val},
      ∀ p, (c.go p).val = b.go p.val := by
  obtain ⟨a, ha⟩ := strSemiAction.{u}
  have cond (e : Iso U V) :
      a.send e s = t ↔ strPres e.go s.val t.val := by
    rw [ha, strSemiTest]
  obtain ⟨c, hc⟩ := strPrinciple b a s t _ cond
  have hh : (fun p => a.send (b.go p) s = t) =
      (fun p => strCarrySemi (b.go p) s = t) := by
    funext p
    rw [ha]
  unfold strPath at c
  rw [← hh]
  exact ⟨c, hc⟩

/-!
**Exercise 32.6 · The size of a loop type.** Consider the semigroup on Bool whose product returns its first input. Show that the type of multiplicative self-relabelings has two distinct elements.

**Solution.** Take the identity and Boolean negation, the latter its own inverse. A product that returns its first argument is associative, since both bracketings return the first of three inputs. Every function preserves that product by reduction. If the two certified relabelings were equal, projecting to the forward map at false would identify false with true.
-/

theorem strTwoLoops :
    ∃ s : strSemi Bool,
      s.val = (fun x _ => x) ∧
      ∃ p q : {e : Iso Bool Bool // strPres e.go s.val s.val}, p ≠ q := by
  have k (x : Bool) : (!(!x)) = x := by cases x <;> rfl
  let d : Iso Bool Bool := ⟨Bool.not, Bool.not, k, k⟩
  let s : strSemi Bool := ⟨fun x _ => x, fun _ _ _ => rfl⟩
  refine ⟨s, rfl, ⟨strId Bool, fun _ _ => rfl⟩,
    ⟨d, fun _ _ => rfl⟩, ?_⟩
  intro h
  have bad : false = true := congrArg (fun p => p.val.go false) h
  cases bad

/-!
Corollary 32.5 transports this distinction back to paths. The proposition asserting the mere existence of a multiplicative isomorphism would collapse the two witnesses. In particular an ordinary quotient of structures by isomorphism cannot serve as the path description obtained here.

For the general structure identity principle in a univalent setting see Section 9.8 of [Homotopy Type Theory](https://homotopytypetheory.org/book/). A useful comparison is to locate the role of univalence in that treatment and the role of the explicit map b in the restriction argument above.
-/

/-!
# 33. A clock with a chosen origin

A clock in this chapter consists of a set of states, a designated initial state and one function that advances the state. We impose no finiteness or periodicity condition. The natural numbers starting at zero and advancing by successor form a clock. A clock with two states that alternates forever gives a different example. So does a clock that jumps to a terminal state on its first tick and stays there forever.

We ask how much of a clock can be reconstructed by recording coincidences of readings. If the readings after three and eight ticks agree, the next two readings will agree too. What information does a complete record of such pairs contain about the clock as a structured object? Before addressing classification we must specify the appropriate comparison.

## A point and an update

A map of clocks carries the origin to the origin and intertwines the two updates. Intertwining means that applying the map after a tick has the same effect as first mapping the state and then ticking the target. A clock isomorphism is a relabeling whose forward function is such a map.
-/

structure strClock (U : Type u) where
  zero : U
  tick : U → U

def strInter (c : strClock U) (d : strClock V) (f : U → V) : Prop :=
  ∀ x, f (c.tick x) = d.tick (f x)

def strMap (c : strClock U) (d : strClock V) (f : U → V) : Prop :=
  f c.zero = d.zero ∧ strInter c d f

def strClockIso (c : strClock U) (d : strClock V) :=
  {e : Iso U V // strMap c d e.go}

def strRelabel (e : Iso U V) (c : strClock U) : strClock V :=
  ⟨e.go c.zero, strConj e c.tick⟩

/-!
**Theorem 33.1 · A displayed clock.** The relabeling of clocks defines an action, and its transport equation from c to d over e holds exactly when the forward map of e is a clock map.

**Proof.** The identity acts on each field by reduction. At a composite, the point travels along the two encoders and the update follows the formula of Proposition 29.5. The transport equation is equality of two records. Equality implies equality of their respective points and updates by projection. Conversely, equality in both fields suffices by decomposition of the records. Use Theorem 29.3 on the update field to obtain exactly the intertwining equation.
-/

theorem strClockAction :
    ∃ a : strAction (fun X : Type u => strClock X),
      (∀ {X Y} (e : Iso X Y) c, a.send e c = strRelabel e c) ∧
      ∀ {X Y} (e : Iso X Y) c d,
        a.send e c = d ↔ strMap c d e.go := by
  let a : strAction (fun X : Type u => strClock X) :=
    ⟨fun e c => strRelabel e c, fun _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨a, fun _ _ => rfl, ?_⟩
  intro X Y e c d
  unfold strMap strInter
  rw [← strSquare]
  constructor
  · intro h
    exact ⟨congrArg strClock.zero h, congrArg strClock.tick h⟩
  · cases d
    rintro ⟨rfl, rfl⟩
    rfl

/-!
By Theorem 32.3 any path presentation of the carriers as in that theorem now yields the clock isomorphisms as the code for paths of clocks. The two equations impose conditions on the very same relabeling. Choosing one relabeling of points and a different relabeling of updates would give an incorrect comparison.

**Exercise 33.2 · Two successful tests that do not combine.** Find two Boolean clocks whose origins can be matched by a relabeling and whose updates can be intertwined by a relabeling, but for which there is no clock isomorphism.

**Solution.** Let both updates be constantly false. Start the first clock at false and the second at true. Negation matches the origins, and the identity intertwines the updates. Any intertwiner must send false to false, by the equation at false. A map taking the first origin to the second would send false to true.
-/

theorem strSeparate :
    ∃ c d : strClock Bool, (∃ e : Iso Bool Bool, e.go c.zero = d.zero)
      ∧ (∃ e : Iso Bool Bool, strInter c d e.go)
      ∧ ¬ Nonempty (strClockIso c d) := by
  have k (x : Bool) : (!(!x)) = x := by cases x <;> rfl
  refine ⟨⟨false, fun _ => false⟩, ⟨true, fun _ => false⟩,
    ⟨⟨Bool.not, Bool.not, k, k⟩, rfl⟩,
    ⟨strId _, fun _ => rfl⟩, ?_⟩
  rintro ⟨⟨e, h, m⟩⟩
  have bad : false = true := (m false).symm.trans h
  cases bad

/-!
## The universal clock

Let the orbit of c at n be the reading after exactly n ticks starting at the origin. Recursion on n supplies the readings. In the following formal declaration strNat lives in the lowest universe. The orbit function itself can take values in any universe.
-/

def strNat : strClock Nat := ⟨0, Nat.succ⟩

def strAt (c : strClock U) : Nat → U
  | 0 => c.zero
  | n + 1 => c.tick (strAt c n)

/-!
**Proposition 33.3 · Maps agree with the orbit.** Any clock map from c to d sends the reading of c at time n to the reading of d at time n.

**Proof.** The claim at zero is the origin equation. At a successor, expand the reading as a tick. Move the map past the tick by intertwining and apply the induction hypothesis to the preceding reading.
-/

theorem strOrbit (c : strClock U) (d : strClock V) (f : U → V)
    (h : strMap c d f) (n : Nat) : f (strAt c n) = strAt d n := by
  induction n with
  | zero => exact h.1
  | succ n ih =>
    rw [strAt, h.2, ih, strAt]

/-!
**Theorem 33.4 · Initiality.** For every clock d on a small set V in the lowest universe, there is exactly one clock map from strNat to d, namely the orbit function.

**Proof.** The two branches of the recursion give preservation of the origin and intertwining with successor. For uniqueness observe that the reading of the natural number clock at n is n, by induction. Consequently Proposition 33.3 forces every clock map from this clock to take n to the reading of d at n. Extensionality gives equality.
-/

theorem strInitial {X : Type} (d : strClock X) :
    strMap strNat d (strAt d) ∧ ∀ f, strMap strNat d f → f = strAt d := by
  refine ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
  intro f h
  funext n
  have hn : strAt strNat n = n := by
    induction n with
    | zero => rfl
    | succ m ih => exact congrArg Nat.succ ih
  have eq := strOrbit _ _ _ h n
  rw [hn] at eq
  exact eq

/-!
## When generation matters

A clock is generated by its origin if every state occurs somewhere in its orbit. Initially we take this to be a proposition. For uniqueness proofs we may use a witness of reachability locally, since the desired conclusion is an equality. Constructing an actual function out of the clock will call for a closer look at the witnesses.
-/

def strGenerated (c : strClock U) : Prop :=
  ∀ x, ∃ n, strAt c n = x

/-!
**Theorem 33.5 · Rigidity from an origin.** If c is generated, any two intertwiners from c to d agreeing at the origin agree as functions.

**Proof.** Induct on the time to show agreement at each orbit reading. The base is assumed, and the intertwining equations reduce the successor step to equality after applying the target tick. Given any state, obtain a time producing it and apply this agreement there. Use extensionality.
-/

theorem strRigid (c : strClock U) (d : strClock V)
    (gen : strGenerated c) (f g : U → V)
    (hf : strInter c d f) (hg : strInter c d g)
    (h : f c.zero = g c.zero) : f = g := by
  have agree (n : Nat) : f (strAt c n) = g (strAt c n) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [strAt, hf, hg, ih]
  funext x
  obtain ⟨n, rfl⟩ := gen x
  exact agree n

/-!
**Exercise 33.6 · An invisible state.** Give two distinct endomorphisms of one clock which agree at every reading of its orbit.

**Solution.** Use Bool with initial value false and the identity tick. Both the identity and the constant false function are clock maps. They agree at every orbit reading by Proposition 33.3 but disagree at true. This clock is not generated, since its orbit stays at false by induction.
-/

theorem strInvisible :
    ∃ (c : strClock Bool) (f g : Bool → Bool),
      strMap c c f ∧ strMap c c g ∧ f ≠ g ∧
        ∀ n, f (strAt c n) = g (strAt c n) := by
  let c : strClock Bool := ⟨false, id⟩
  have hf : strMap c c id := ⟨rfl, fun _ => rfl⟩
  have hg : strMap c c (fun _ => false) := ⟨rfl, fun _ => rfl⟩
  refine ⟨c, id, fun _ => false, hf, hg, ?_, ?_⟩
  · intro h
    have bad : true = false := congrFun h true
    cases bad
  · intro n
    exact (strOrbit _ _ _ hf n).trans (strOrbit _ _ _ hg n).symm

/-!
# 34. The kernel of an orbit

Cover the names on a clock face. An observer can still announce whether two readings are the same. Record a relation K on natural numbers by declaring m related to n when the readings at times m and n coincide. This is the kernel relation of the orbit map. Like all kernel relations it is reflexive, symmetric and transitive, by the corresponding laws for equality. It carries an extra piece of information coming from the dynamics.

## Equal readings have equal futures

The update is deterministic. Two distinct states might eventually agree, so the converse to the following result deserves separate consideration.
-/

def strK (c : strClock U) (m n : Nat) : Prop :=
  strAt c m = strAt c n

def strFiner (c : strClock U) (d : strClock V) : Prop :=
  ∀ m n, strK c m n → strK d m n

/-!
**Proposition 34.1 · Time translation.** If m and n are related in the kernel of c, then adding any common delay k on the right leaves the times related.

**Proof.** At zero delay use the assumed equality. For the next delay, both new readings are obtained by applying the tick to the readings for the preceding delay. Apply the tick to the induction hypothesis.
-/

theorem strFuture (c : strClock U) (m n : Nat)
    (h : strK c m n) (k : Nat) : strK c (m+k) (n+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg c.tick ih

/-!
**Exercise 34.2 · Equal futures with unequal pasts.** Find a generated clock where cancellation of a one-tick delay fails.

**Solution.** Start at false and tick constantly to true. Both states occur at times zero and one. Times one and two coincide in value, while zero and one have different readings. A single lost bit of information breaks backwards cancellation.
-/

theorem strLostBit :
    ∃ c : strClock Bool, strGenerated c ∧ strK c 1 2 ∧ ¬ strK c 0 1 := by
  refine ⟨⟨false, fun _ => true⟩, ?_, rfl, ?_⟩
  · intro x
    cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro h
    have bad : false = true := h
    cases bad

/-!
**Proposition 34.3 · Maps can only add coincidences.** If there is a clock map from c to d, then the kernel of c is contained in the kernel of d.

**Proof.** Given equal readings in c, apply the map. Proposition 33.3 rewrites their two images as the readings of d at those same times, which proves the inclusion.
-/

theorem strKernelMap (c : strClock U) (d : strClock V)
    (f : U → V) (h : strMap c d f) : strFiner c d := by
  intro m n hm
  unfold strK
  rw [← strOrbit c d f h m, ← strOrbit c d f h n]
  exact congrArg f hm

/-!
## Turning an inclusion into a function

Suppose the kernel of c is contained in that of d. Every reading of c at time n has an intended image, the reading of d at n. If two times name the same state, the inclusion promises that they prescribe the same image. To apply this recipe to an arbitrary state x, we must obtain a time for x.

A schedule for c supplies a specific time for each state together with evidence that it gives the requested reading. A choice of first occurrence would do, but minimality plays no role. The formal construction below takes the schedule as input. Thus its computational content can be used independently of any choice principle.
-/

structure strSchedule (c : strClock U) where
  time : U → Nat
  hit : ∀ x, strAt c (time x) = x

def strRead {c : strClock U} (r : strSchedule c)
    (d : strClock V) (x : U) : V :=
  strAt d (r.time x)

/-!
**Lemma 34.4 · The factorization equation.** For a schedule r on c and an inclusion of its kernel in the kernel of d, the reading map strRead sends the reading at n to the reading of d at n.

**Proof.** The chosen time for the reading at n need not be n. Nevertheless it produces the same reading in c as n by the schedule law. Apply kernel inclusion to these two times. The resulting equality in d is the desired equation.
-/

theorem strFactor {c : strClock U} (r : strSchedule c)
    (d : strClock V) (h : strFiner c d) (n : Nat) :
    strRead r d (strAt c n) = strAt d n := by
  exact h _ _ (r.hit (strAt c n))

/-!
**Theorem 34.5 · The reading map respects the clock.** Under the hypotheses of Lemma 34.4, the function strRead is a clock map.

**Proof.** The factorization equation at zero gives the origin condition. To prove intertwining at x, first replace x by the reading at its chosen time n. The reading after a tick is the reading at the successor of n. Apply the factorization equation at both the successor and n. The two target expressions then agree by the definition of the target orbit.
-/

theorem strReadMap {c : strClock U} (r : strSchedule c)
    (d : strClock V) (h : strFiner c d) :
    strMap c d (strRead r d) := by
  refine ⟨strFactor r d h 0, ?_⟩
  intro x
  rw [← r.hit x]
  exact (strFactor r d h (r.time x + 1)).trans
    (congrArg d.tick (strFactor r d h (r.time x))).symm

/-!
**Exercise 34.6 · Remove the schedule from the conclusion.** With kernel inclusion as above show that any two schedules for the source yield equal reading maps into d.

**Solution.** At a state x use the two schedule laws to see that the two times are related in c. Include this relation into that of d and apply extensionality. The argument compares times only after mapping them to readings.
-/

theorem strIndependent {c : strClock U} (r s : strSchedule c)
    (d : strClock V) (h : strFiner c d) :
    strRead r d = strRead s d := by
  funext x
  exact h _ _ ((r.hit x).trans (s.hit x).symm)

/-!
**Corollary 34.7 · A homomorphism test.** For a generated clock c, the existence of a clock map to d is equivalent to inclusion of its kernel in the kernel of d. Such maps agree whenever they exist.

**Proof.** The necessary inclusion is Proposition 34.3. Given inclusion, choose one time for each source state using classical choice on the generation hypothesis. The resulting schedule supplies a map by Theorem 34.5. Any two such maps send the origin to the same state, hence agree by Theorem 33.5. The appeal to choice here is confined to constructing the schedule in this proof.
-/

theorem strExistence (c : strClock U) (d : strClock V)
    (gen : strGenerated c) :
    ((∃ f, strMap c d f) ↔ strFiner c d) ∧
    ∀ f g, strMap c d f → strMap c d g → f = g := by
  constructor
  · constructor
    · rintro ⟨f, h⟩
      exact strKernelMap c d f h
    · intro h
      let r : strSchedule c :=
        ⟨fun x => Classical.choose (gen x),
         fun x => Classical.choose_spec (gen x)⟩
      exact ⟨strRead r d, strReadMap r d h⟩
  · intro f g hf hg
    exact strRigid c d gen f g hf.2 hg.2 (hf.1.trans hg.1.symm)

/-!
# 35. Classifying generated clocks

A classification by invariants should answer three questions. Do isomorphic objects receive the same invariant? Does equality of invariants force an isomorphism? Which proposed values of the invariant actually occur? Here all three have exact answers. The first two will follow by studying maps. For the third we shall construct a clock from scratch.

## Completeness and uniqueness

**Lemma 35.1 · A pointed inverse.** If e is a carrier isomorphism and its forward map is a clock map from c to d, then its backward map is a clock map from d to c.

**Proof.** Substitute the image of the old origin for the new origin and cancel. To show intertwining at y, compare the two results after encoding. The left side becomes the tick of y. On the right use the forward intertwining equation at the decoding of y and cancel again. The encoder is injective by Lemma 29.1.
-/

theorem strClockInverse (c : strClock U) (d : strClock V)
    (e : Iso U V) (h : strMap c d e.go) :
    strMap d c e.back := by
  constructor
  · rw [← h.1, e.left]
  · intro y
    apply (strCancel e _ _).mp
    rw [e.right, h.2, e.right]

/-!
**Exercise 35.2 · No nontrivial return map.** Let f map c to d and g map d to c as clocks. Prove that applying g after f returns every state of c if c is generated. Do we need generation of d?

**Solution.** At a reading of c the first map reaches the corresponding reading of d. The return map restores the reading of c by Proposition 33.3. Every state of c has such a presentation. No generation of d was used.
-/

theorem strReturnMap (c : strClock U) (d : strClock V)
    (gen : strGenerated c) (f : U → V) (g : V → U)
    (hf : strMap c d f) (hg : strMap d c g) :
    ∀ x, g (f x) = x := by
  intro x
  obtain ⟨n, rfl⟩ := gen x
  rw [strOrbit c d f hf, strOrbit d c g hg]

/-!
**Theorem 35.3 · Classification by coincidences.** For generated clocks c and d there is a clock isomorphism precisely when the kernel relations agree at every pair of times.

**Proof.** An isomorphism gives clock maps in both directions by Lemma 35.1. Proposition 34.3 gives both inclusions. Conversely use Corollary 34.7 on the two inclusions to obtain maps in both directions. Apply Exercise 35.2 separately to the two generated clocks. The maps are mutual inverses, and the forward map already has the two required preservation laws.
-/

theorem strClassify (c : strClock U) (d : strClock V)
    (gc : strGenerated c) (gd : strGenerated d) :
    Nonempty (strClockIso c d) ↔ ∀ m n, strK c m n ↔ strK d m n := by
  constructor
  · rintro ⟨⟨e, h⟩⟩ m n
    exact ⟨strKernelMap c d _ h m n,
      strKernelMap d c _ (strClockInverse c d e h) m n⟩
  · intro k
    obtain ⟨f, hf⟩ := (strExistence c d gc).1.mpr
      (fun m n => (k m n).mp)
    obtain ⟨g, hg⟩ := (strExistence d c gd).1.mpr
      (fun m n => (k m n).mpr)
    exact ⟨⟨⟨f, g, strReturnMap c d gc f g hf hg,
      strReturnMap d c gd g f hg hf⟩, hf⟩⟩

/-!
The conclusion refers to existence. In the setting of the preceding chapters it matters whether passage to existence has lost information. A highlighted property of this particular classification is that the pointed isomorphism type between two given generated clocks is already a proposition in the sense of having at most one element.

**Proposition 35.4 · The comparison is unique.** If c is generated then any two clock isomorphisms from c to d agree.

**Proof.** The forward functions are clock maps and agree by Corollary 34.7. By Lemma 29.2 the full carrier isomorphisms agree. The remaining fields are proofs of the preservation equations, so subtype extensionality finishes.
-/

theorem strUniqueClock (c : strClock U) (d : strClock V)
    (gc : strGenerated c) (p q : strClockIso c d) : p = q := by
  have h := (strExistence c d gc).2 _ _ p.property q.property
  exact Subtype.ext (strIsoExt _ _ (congrFun h))

/-!
## Realizing all admissible records

An admissible record is an equivalence relation on natural numbers stable under taking successors of both arguments. These conditions are necessary by equality and Proposition 34.1. Given such a record, treat each equivalence class as one reading. Tick by adding one to a representative. The stability assumption ensures this does not depend on the representative.

The Lean type Setoid packages the relation r with its equivalence laws. The function Quotient.mk sends a time to its class. The lift operation defines a function on classes once the proposed function on representatives has been shown to agree on related inputs.
-/

def strStable (r : Setoid Nat) : Prop :=
  ∀ i j, r.r i j → r.r (i+1) (j+1)

def strQuot (r : Setoid Nat) (h : strStable r) : strClock (Quotient r) :=
  ⟨Quotient.mk r 0, Quotient.lift (fun n => Quotient.mk r (n+1))
    (fun i j hij => Quotient.sound (h i j hij))⟩

/-!
**Lemma 35.5 · Reading a class.** At time n the quotient clock displays the class of n.

**Proof.** Its origin is the class of zero. Assuming the reading at n is the class of n, apply the definition of tick on that representative. The output is the class of the successor, as required.
-/

theorem strQuotReading (r : Setoid Nat) (h : strStable r) (n : Nat) :
    strAt (strQuot r h) n = Quotient.mk r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [strAt, ih]
    rfl

/-!
**Theorem 35.6 · Realization.** The quotient clock is generated, and its kernel agrees with the prescribed relation on every pair of times.

**Proof.** Each class is represented by a natural number, so quotient induction reduces reachability to the class of a given n. Lemma 35.5 gives the required time. For the kernel comparison that same lemma reduces the left side to equality of the two classes. Soundness of the quotient turns related representatives into equal classes. Exactness recovers the relation from equality of classes.
-/

theorem strRealize (r : Setoid Nat) (h : strStable r) :
    strGenerated (strQuot r h) ∧
      ∀ i j, strK (strQuot r h) i j ↔ r.r i j := by
  constructor
  · intro x
    refine Quotient.inductionOn x ?_
    intro n
    exact ⟨n, strQuotReading r h n⟩
  · intro i j
    unfold strK
    rw [strQuotReading, strQuotReading]
    exact ⟨Quotient.exact, Quotient.sound⟩

/-!
**Exercise 35.7 · The boundary of the classification.** Show that two clocks can have identical coincidence records even though their carriers are not isomorphic.

**Solution.** Give Unit and Bool the identity tick. Use the unique origin in Unit and start Bool at false. Both orbits stay at their origins, so every pair of times is related. An isomorphism from Unit to Bool would have to decode false and true to the same input. Encoding that input back gives the impossible equality of the two Boolean values. The state true is unreachable.
-/

theorem strHiddenState :
    ∃ (c : strClock Unit) (d : strClock Bool),
      (∀ m n, strK c m n ↔ strK d m n) ∧ ¬ Nonempty (Iso Unit Bool) := by
  have still {X : Type} (x : X) (n : Nat) :
      strAt ⟨x, id⟩ n = x := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  refine ⟨⟨(), id⟩, ⟨false, id⟩, ?_, ?_⟩
  · intro m n
    unfold strK
    simp only [still]
  · rintro ⟨e⟩
    have hb : e.back false = e.back true := Subsingleton.elim _ _
    have bad : false = true := (strCancel (strRev e) _ _).mp hb
    cases bad

/-!
# 36. Forgetting the origin

A generated clock has only the identity pointed automorphism by Proposition 35.4. Remove the marked origin from the structure while leaving the tick in place. The underlying update can now have many automorphisms. We will prove that for a generated clock returning to its origin after a positive number of ticks, an automorphism of the update is specified by choosing any single state. We retain the old origin as a coordinate for this calculation.

Think of a dial with equally spaced unlabeled marks and an arrow pointing clockwise from each mark to the next. A rotation is allowed. A reflection would reverse the arrows unless clockwise and counterclockwise successors happen to agree. Our classification below uses no picture of a circle and requires no prior count of the states.

## Counting rotations without counting states

An automorphism of the update is a relabeling commuting with the tick. A delay of n ticks is defined at every input by iterating the update from that input. At the origin this gives the old orbit.
-/

def strSym (c : strClock U) :=
  {e : Iso U U // strInter c c e.go}

def strDelay (c : strClock U) : Nat → U → U
  | 0, x => x
  | n + 1, x => c.tick (strDelay c n x)

/-!
**Lemma 36.1 · Iteration from the origin.** Every delay commutes with a tick and takes the origin to the orbit reading at that delay.

**Proof.** The zero delay is the identity and leaves the origin at its initial reading. To add one tick, apply the tick to both sides of each previous equation. The new right sides are exactly a tick applied to the new delayed value and the next orbit reading, respectively.
-/

theorem strIterate (c : strClock U) (n : Nat) :
    strInter c c (strDelay c n) ∧ strDelay c n c.zero = strAt c n := by
  induction n with
  | zero => exact ⟨fun _ => rfl, rfl⟩
  | succ n ih =>
    exact ⟨fun x => congrArg c.tick (ih.1 x), congrArg c.tick ih.2⟩

/-!
**Proposition 36.2 · A local return gives a global period.** Suppose c is generated and its reading at time n is the origin. The delay by n is the identity function on all states.

**Proof.** The delay and the identity both commute with a tick. By Lemma 36.1 and the return assumption they agree at the origin. Rigidity in Theorem 33.5 extends this agreement throughout the generated clock.
-/

theorem strPeriod (c : strClock U) (gen : strGenerated c)
    (n : Nat) (h : strAt c n = c.zero) : strDelay c n = id := by
  exact strRigid c c gen _ id (strIterate c n).1
    (fun _ => rfl) ((strIterate c n).2.trans h)

/-!
**Exercise 36.3 · A reversible step.** Suppose c is generated and returns to the origin after k plus one ticks. Construct a relabeling whose forward function is the tick.

**Solution.** Use delay by k as an inverse. A tick following this delay is the delay by k plus one, which is the identity by Proposition 36.2. A tick before the delay gives the same outcome by Lemma 36.1. The expression of the return time as a successor is used here to isolate a last tick.
-/

theorem strStepIso (c : strClock U) (gen : strGenerated c)
    (k : Nat) (h : strAt c (k+1) = c.zero) :
    ∃ e : Iso U U, e.go = c.tick := by
  have r (x : U) : c.tick (strDelay c k x) = x :=
    congrFun (strPeriod c gen (k+1) h) x
  exact ⟨⟨c.tick, strDelay c k,
    fun x => ((strIterate c k).1 x).trans (r x), r⟩, rfl⟩

/-!
## The orbit of an automorphism

**Lemma 36.4 · Realizing a destination.** Suppose c is generated and the tick is the forward map of a relabeling e. For each state x there exists an automorphism of the update taking the origin to x.

**Proof.** Choose a time n producing x. Induct on n. For time zero the identity works. Given a relabeling reaching the reading at n, follow it by e. The new forward function still commutes with the tick, since applying one more tick preserves the previous commutation equation. Its value at the origin is the new reading.
-/

theorem strReachSym (c : strClock U) (gen : strGenerated c)
    (e : Iso U U) (he : e.go = c.tick) (x : U) :
    ∃ p : strSym c, p.val.go c.zero = x := by
  obtain ⟨n, rfl⟩ := gen x
  induction n with
  | zero => exact ⟨⟨strId _, fun _ => rfl⟩, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨⟨strThen p.val e, ?_⟩, ?_⟩
    · intro y
      change e.go (p.val.go (c.tick y)) = c.tick (e.go (p.val.go y))
      rw [he, p.property]
    · change e.go (p.val.go c.zero) = _
      rw [he, hp, strAt]

/-!
**Theorem 36.5 · A state for each symmetry.** For a generated clock with a positive return time, evaluation at the origin gives an isomorphism from the type of automorphisms of the update to the type of states.

**Proof.** By Exercise 36.3 the tick is a relabeling. Lemma 36.4 gives a symmetry taking the origin to each state. Choose such a symmetry as the inverse image of each state. Evaluation after this choice gives the state by construction. Starting from a symmetry, the chosen symmetry at its destination agrees with it at the origin. Theorem 33.5 identifies the maps, Lemma 29.2 identifies the relabelings, and subtype extensionality identifies the symmetries.
-/

theorem strSymmetry (c : strClock U) (gen : strGenerated c)
    (k : Nat) (h : strAt c (k+1) = c.zero) :
    ∃ b : Iso (strSym c) U, ∀ p, b.go p = p.val.go c.zero := by
  obtain ⟨e, he⟩ := strStepIso c gen k h
  have r := strReachSym c gen e he
  let f (x : U) := Classical.choose (r x)
  have hf (x : U) : (f x).val.go c.zero = x := Classical.choose_spec (r x)
  refine ⟨⟨fun p => p.val.go c.zero, f, ?_, hf⟩, fun _ => rfl⟩
  intro p
  apply Subtype.ext
  apply strIsoExt
  exact congrFun (strRigid c c gen _ _
    (f (p.val.go c.zero)).property p.property (hf _))

/-!
## Multiplication and a missing hypothesis

The automorphisms compose by using the composite of their relabelings. Their commutation equations paste by substitution, the identity commutes, and the inverse commutes by applying the forward map to its proposed commutation equation and cancelling. Thus they form a group. Commutativity of this group is more special.

**Theorem 36.6 · Commuting endomorphisms.** On a generated clock, any two functions f and g commuting with the tick commute with one another. A positive return time is unnecessary.

**Proof.** Pick a time n at which the reading is the value of f at the origin. Lemma 36.1 and rigidity imply that f equals delay by n everywhere. Any function g intertwining the tick commutes with that delay, by induction on n. At zero this is immediate, and at a successor move g past one tick and apply the induction hypothesis.
-/

theorem strAbelian (c : strClock U) (gen : strGenerated c)
    (f g : U → U) (hf : strInter c c f) (hg : strInter c c g)
    (x : U) : f (g x) = g (f x) := by
  obtain ⟨n, hn⟩ := gen (f c.zero)
  have eq := strRigid c c gen _ _ hf (strIterate c n).1
    (((strIterate c n).2.trans hn).symm)
  have movePast (m : Nat) : strDelay c m (g x) = g (strDelay c m x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [strDelay, strDelay, hg, ih]
  rw [eq]
  exact movePast n

/-!
**Exercise 36.7 · A direction that cannot be reversed.** The natural number clock is generated. Can a symmetry of its update take zero to one?

**Solution.** Its orbit at n is n by induction, proving generation. An intertwiner taking zero to one agrees there with successor, which commutes with itself. Rigidity therefore identifies the forward function with successor. An inverse would have to supply a predecessor of zero, impossible for a natural number.
-/

theorem strNoShift :
    strGenerated strNat ∧ ¬ ∃ p : strSym strNat, p.val.go 0 = 1 := by
  have gen : strGenerated strNat := by
    intro n
    refine ⟨n, ?_⟩
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  refine ⟨gen, ?_⟩
  rintro ⟨p, hp⟩
  have eq : p.val.go = Nat.succ :=
    strRigid _ _ gen _ _ p.property (fun _ => rfl) hp
  have bad := p.val.right 0
  rw [eq] at bad
  cases bad

/-!
A choice of origin converted symmetries into states in Theorem 36.5. Moving the origin changes that correspondence. What survives without a chosen origin is a free and transitive action. This observation is the entry point to the theory of torsors, where a system of coordinates may exist locally even when no compatible global choice has been made.
-/

/-!
# 37. A circle given by its eliminator

Imagine marking one point b on a circular track. A runner starts at b and returns to b. The endpoints alone reveal nothing about the trip. What observation could distinguish a positive turn from a negative one? We will build a family over the circle that remembers the number of turns. The difficult step will be showing that this observation is complete.

## A point and a loop

In the following mathematical argument assume homotopy type theory with univalence, function extensionality, and a higher inductive circle S. The circle has a point constructor b and a path constructor l from b to b. We compose paths in travel order. A loop means any path from b to b, while l denotes this particular generator. Write ap for the action of a function on a path.

Here are the rules we will use. To define a map from S into a type T, give a point t of T and a path r from t to t. The resulting map sends b to t and its action on l is identified with r. To give a section of a family P on S, give a point a of P b and an identification of the transport of a along l with a. The section takes value a at b and its dependent action on l computes to the specified identification. We use the usual point computation and allow the path computations to be propositional.

For example the constant map to b comes from the reflexive loop. A map that traverses the circle twice comes from l followed by l. Their point data coincide. We will obtain a way to distinguish their effects on paths without drawing curves or appealing to the real line.

A tempting shortcut is to say that every loop is a word formed from l and its reverse because these are the only named generators. The eliminator above gives data at a point and along one path to construct a section on S. It gives no induction principle directly on arbitrary loops with both endpoints fixed. We will return to this gap in Chapters 39 and 40.

## A separate calculation with words

The Lean calculations in Chapters 37 through 42 study discrete objects. We prove facts about words, their cancellation quotient, bijections and covers of sets. The mathematical argument for the higher inductive circle will explicitly invoke the rules above. The bridge from arbitrary paths of S to the integer calculation is an argument in homotopy type theory, outside the native Lean statements.

Represent a recorded traversal by a finite list of signs. A true entry is a forward step and a false entry a backward step. Given an isomorphism e of a set with itself, read a forward step as its forward map and a backward step as its inverse. Read the list from the left, updating the current value before reading the remaining signs. The empty list leaves that value alone.
-/

def cirStep (e : Iso U U) (d : Bool) (a : U) : U :=
  if d then e.go a else e.back a

def cirRun (e : Iso U U) : List Bool → U → U
  | [], a => a
  | d :: w, a => cirRun e w (cirStep e d a)

/-!
**Lemma 37.1 · Reading a joined record.** Running the concatenation of two words u and v acts by running u first and then running v on its output.

**Proof.** Induct on u while leaving the starting state arbitrary. For an empty u both expressions run v. For a leading sign d, first update the state according to d on both sides. Apply the induction hypothesis to the remaining word at this updated state.
-/

theorem cirJoin (e : Iso U U) (u v : List Bool) (a : U) :
    cirRun e (u ++ v) a = cirRun e v (cirRun e u a) := by
  induction u generalizing a with
  | nil => rfl
  | cons d u ih => exact ih (cirStep e d a)

/-!
**Lemma 37.2 · Immediate reversal.** Inserting a sign d followed by its opposite before any word w leaves the result unchanged for every initial state.

**Proof.** A positive step followed by a negative one invokes the left inverse law. In the other order use the right inverse law. In either case w starts at exactly the original state.
-/

theorem cirCancel (e : Iso U U) (d : Bool) (w : List Bool) (a : U) :
    cirRun e (d :: (!d) :: w) a = cirRun e w a := by
  cases d
  · exact congrArg (cirRun e w) (e.right a)
  · exact congrArg (cirRun e w) (e.left a)

/-!
**Exercise 37.3 · Erasing a detour.** Suppose an arbitrary prefix u precedes an immediate reversal and an arbitrary suffix v follows it. Prove that the whole word acts just like u followed by v.

**Solution.** Split off the common prefix by Lemma 37.1 on both sides. With the state now equal to the result of running u, apply Lemma 37.2 to the reversal at the start of the remaining word. The state before the reversal is generally different from the initial state.
-/

theorem cirDetour (e : Iso U U) (u v : List Bool) (d : Bool) (a : U) :
    cirRun e (u ++ d :: (!d) :: v) a = cirRun e (u ++ v) a := by
  rw [cirJoin, cirJoin]
  exact cirCancel e d v _

/-!
Reversing a journey involves two operations. Reverse the order of the signs, and change each sign to its opposite. This description applies even to an itinerary containing reversals.
-/

def cirReturn (w : List Bool) := w.reverse.map Bool.not

/-!
**Theorem 37.4 · Undoing a journey.** For every word w, running its return word after w restores the initial state.

**Proof.** Induct on w with the starting state arbitrary. The empty word is immediate. If w begins with d, the return word first undoes the tail and then takes the opposite of d. By the induction hypothesis at the updated state the first part returns to the state just after d. The remaining step cancels d by the appropriate inverse law.
-/

theorem cirUndo (e : Iso U U) (w : List Bool) (a : U) :
    cirRun e (cirReturn w) (cirRun e w a) = a := by
  induction w generalizing a with
  | nil => rfl
  | cons d w ih =>
    have h : cirReturn (d :: w) = cirReturn w ++ [!d] := by
      simp [cirReturn]
    rw [h, cirJoin]
    change cirStep e (!d) (cirRun e (cirReturn w)
      (cirRun e w (cirStep e d a))) = a
    rw [ih]
    cases d
    · exact e.right a
    · exact e.left a

/-!
**Exercise 37.5 · Recover the initial state.** If two states give the same output after the same itinerary, prove that they were equal. Must the itinerary be reduced?

**Solution.** Apply the return word to the equality of outputs and substitute Theorem 37.4 on both sides. The theorem applied to arbitrary words, so internal reversals do not affect this test.
-/

theorem cirRecover (e : Iso U U) (w : List Bool) (a b : U)
    (h : cirRun e w a = cirRun e w b) : a = b := by
  have k := congrArg (cirRun e (cirReturn w)) h
  rw [cirUndo, cirUndo] at k
  exact k

/-!
**Exercise 37.6 · A detector that misses two turns.** Use a two-point state space to distinguish a single forward step from the empty word. Show that the same detector cannot distinguish a pair of forward steps from the empty word, even when one can choose either initial state.

**Solution.** Make the forward and backward maps both exchange the two Booleans. Two applications restore each input by cases. On input false one forward step yields true, while the empty word returns false. The double step returns the original Boolean at both inputs. Recording the parity of a journey loses its sign and some of its length.
-/

theorem cirParityTest :
    ∃ e : Iso Bool Bool, cirRun e [true] false ≠ cirRun e [] false ∧
      ∀ a, cirRun e [true,true] a = cirRun e [] a := by
  have twice (a : Bool) : (!(!a)) = a := by cases a <;> rfl
  exact ⟨⟨Bool.not,Bool.not,twice,twice⟩, by decide +revert, twice⟩

/-!
# 38. The integer cover

The two-point detector failed because the second forward step erased the effect of the first. To prevent this, put a different mark at every integer height and make a positive step raise the mark by one. Since the generator has an inverse, we also need marks below zero. The naturals alone would leave no predecessor of zero.

## Making a family by univalence

Return to the higher inductive circle. Fix a univalent universe containing the integers Z, which we take with their usual set structure. Successor on Z is an equivalence with inverse predecessor. Let u be the path in the universe that univalence assigns to this equivalence. Circle recursion into the universe gives a family C whose value at b is Z and whose action on l is u. This family is called the integer cover.

**Figure 38 · One base point, many heights.** Read the upper row as three successive lifts. Every downward arrow lands at the same base point b. Each lower arrow represents the generating loop.

Here is the computation that gives the construction its force. Transport in C along any path p is transport in the family assigning each type to itself along the action of C on p. To check this, hold the starting point fixed and perform path induction with variable endpoint. Both transports become the identity at reflexivity. Specializing to l and substituting the path computation of circle recursion gives transport along u in the universe. By the inverse law of univalence this map is successor. This is an equality of maps, which is all we need. Transport along the reverse loop is predecessor because the two transports undo each other by path induction.

Had we specified the constant family with value Z, transport around the generator would have been the identity. Indeed transport in a constant family preserves each entry by path induction. The fiber at the marked point alone does not determine the behavior of a covering family.

## Lifting a path

Given a path p from x to y and a value a in C x, transport gives the endpoint in C y of a lifted path starting at a. More precisely, the possible endpoints with evidence form the dependent sum of c in C y and paths from the transport of a to c. This is contractible, centered at that transported value with reflexivity. To compare with any other pair, eliminate its evidence with c variable. The resulting pair is the center. By the description of paths in a total space, this is exactly the data needed above the given base path.

For a word of signs, lifting is the following integer calculation. Define the displacement of a word by adding the signed contributions of its entries. We shall prove that the lifted action is translation by this displacement.
-/

def cirShift : Iso Int Int where
  go n := n + 1
  back n := n - 1
  left n := Int.add_sub_cancel n 1
  right n := Int.sub_add_cancel n 1

def cirDelta (d : Bool) : Int := if d then 1 else -1

def cirWind : List Bool → Int
  | [] => 0
  | d :: w => cirDelta d + cirWind w

/-!
**Theorem 38.1 · Translation formula.** Starting at height k, the lift of w under the shift ends at k plus the displacement of w.

**Proof.** Induct on the word keeping k arbitrary. For the empty list use the zero displacement. If d is first, the actual step adds its signed contribution to k by the definition of the shift. Apply the induction hypothesis at this new height, then reassociate the two additions. No cancellation assumptions on the record are needed.
-/

theorem cirTranslation (w : List Bool) (k : Int) :
    cirRun cirShift w k = k + cirWind w := by
  induction w generalizing k with
  | nil => exact (Int.add_zero k).symm
  | cons d w ih =>
    have step : cirStep cirShift d k = k + cirDelta d := by
      cases d <;> rfl
    rw [cirRun, ih, step, cirWind, Int.add_assoc]

/-!
**Lemma 38.2 · Displacement of a composite.** The displacement of u followed by v is the sum of their displacements.

**Proof.** Start at zero and run the joined record. Use Lemma 37.1 to split the computation, then apply Theorem 38.1 to the joined record, to v starting at the intermediate height and to u starting at zero. Removing the two additions of zero gives the formula.
-/

theorem cirAdditive (u v : List Bool) :
    cirWind (u ++ v) = cirWind u + cirWind v := by
  have h := cirJoin cirShift u v 0
  simp only [cirTranslation, Int.zero_add] at h
  exact h

/-!
**Exercise 38.3 · Sign of the return journey.** Determine the displacement of the return word using only the action of the integer cover and the fact that the return journey undoes the original one.

**Solution.** Start at zero and traverse w, then its return. Theorem 37.4 says the output is zero. The translation formula says the output is the sum of the two displacements. Solving the equality gives the negative of the original displacement.
-/

theorem cirNegative (w : List Bool) :
    cirWind (cirReturn w) = -cirWind w := by
  have h := cirUndo cirShift w 0
  rw [cirTranslation, cirTranslation] at h
  omega

/-!
**Exercise 38.4 · Two observers.** If lifts of u and v from one common height have equal endpoints, must they have equal endpoints from every common height? Give an exact criterion.

**Solution.** The criterion is equality of displacements. Substitute Theorem 38.1 in the observed equality and cancel the common initial height. With equal displacements one may add any initial height to both sides. Thus one observer suffices even when the height of that observer is unknown.
-/

theorem cirObservers (u v : List Bool) (k : Int) :
    cirRun cirShift u k = cirRun cirShift v k ↔
    cirWind u = cirWind v ∧
    ∀ j, cirRun cirShift u j = cirRun cirShift v j := by
  constructor
  · intro h
    rw [cirTranslation, cirTranslation] at h
    have same : cirWind u = cirWind v := by omega
    exact ⟨same, fun j => by rw [cirTranslation, cirTranslation, same]⟩
  · exact fun h => h.2 k

/-!
## Recovering all intermediate heights

An endpoint calculation can return the right answer even when a claimed itinerary has impossible intermediate values. Retain the height after each step in a second list. We can ask independently whether a proposed list is a valid lift. An empty record requires an empty list of heights. For each sign, the next entry must differ from the current height by its contribution, and the remaining entries must form a valid lift from there.
-/

def cirTrace : List Bool → Int → List Int
  | [], _ => []
  | d :: w, k => (k + cirDelta d) :: cirTrace w (k + cirDelta d)

def cirFollows : List Bool → Int → List Int → Prop
  | [], _, [] => True
  | d :: w, k, j :: t => j = k + cirDelta d ∧ cirFollows w j t
  | _, _, _ => False

/-!
**Theorem 38.5 · Unique recorded lift.** A list of heights is a valid lift of w from k exactly when it equals the list computed by cirTrace.

**Proof.** Induct on w leaving k and the proposed list free. For an empty word the only possible list is empty. For a nonempty word the list must start with a height j. Validity forces j to be k plus the first signed contribution, and at that height the induction hypothesis determines the entire tail. Conversely equality with the computed list gives this first height and a computed tail, which is valid by the reverse implication of the induction hypothesis.
-/

theorem cirUniqueTrace (w : List Bool) (k : Int) (t : List Int) :
    cirFollows w k t ↔ t = cirTrace w k := by
  induction w generalizing k t with
  | nil => cases t <;> simp [cirFollows, cirTrace]
  | cons d w ih =>
    cases t with
    | nil => simp [cirFollows, cirTrace]
    | cons j t =>
      constructor
      · rintro ⟨rfl,h⟩
        exact congrArg (List.cons _) ((ih _ _).mp h)
      · intro h
        rw [h]
        exact ⟨rfl, (ih _ _).mpr rfl⟩

/-!
**Example 38.6 · A corrupted record.** Take a forward step, a backward step and another forward step from height three. The correct list of heights is four, three, four. A record giving four, five, four has the correct final height but fails the lift test.

**Proof.** The signed contributions are one, minus one and one. Successive addition gives the proposed correct list. In the other record the second entry would have to equal four minus one, whereas it is five. The two computations are on concrete integers and can also be reduced directly.
-/

theorem cirBadTrace :
    cirTrace [true,false,true] 3 = [4,3,4] ∧
    ¬ cirFollows [true,false,true] 3 [4,5,4] := by
  rw [cirUniqueTrace]
  decide

/-!
# 39. Encoding paths by their endpoints

The last chapter computes the endpoint of a lift once we have a list of signs. The main problem remains. How do we encode an arbitrary path of the circle, given no such list? The construction of C supplies transport along every path. We can therefore run the experiment directly.

## Leave the endpoint free

For x in S define encode at x to send a path p from b to x to the transport of zero along p in C. Its result belongs to C x. At x equal to b we obtain an integer, the winding number. The definition with varying x is crucial. Path induction on p will become available precisely because we have kept the endpoint free.

To attempt an inverse, first work at b. Write L(n) for the loop consisting of n copies of l when n is nonnegative and the absolute value of n copies of the reverse of l otherwise. Use the reflexive path at zero and append steps on the right. For every integer n we have a comparison of L(n) followed by l with L(n + 1). For nonnegative n this is the defining construction. For n equal to minus one it cancels the reverse loop against l. For n below minus one, expose the final reverse step, reassociate and cancel. The path laws used here follow by eliminating paths with their endpoints variable before specializing to loops.

The rule sending n to L(n) is an inverse candidate at the basepoint. Encoding L(n) gives n. Indeed repeated transport along a positive step adds one by Chapter 38, and transport along a negative step subtracts one. Induction on the number of steps proves the assertion for each sign, with zero as the common starting case.

## Why a family of decoders exists

To use path induction we need a decoder at every x. Its type is the family D assigning to x the functions from C x to paths from b to x. We have a seed in D at b, namely L. Circle induction requires a comparison between the transport of L around l in D and L itself.

For a general path q from x to y, transport of a function in D is calculated by first taking the input in C y back along q, applying the old function, and appending q to its output path. To prove the formula, eliminate q with y free. Input transport becomes the identity, and appending the reflexive path agrees with the original path by the right unit law. Function extensionality gives the formula as an equality of functions.

Apply this calculation to the generator. At integer k the transported function gives L(k minus one) followed by l. The comparison for powers identifies this with L(k). Function extensionality now supplies exactly the loop datum required by circle induction. We obtain decode at x from C x to paths from b to x with the prescribed value L at b. Notice that the input moved in the opposite direction from the output.

## Normal representatives for integer codes

For the word model we carry out the first inverse computation explicitly. A nonnegative integer represented by a natural n gives n copies of true. A negative integer is represented in Lean by negSucc n, meaning minus the successor of n. It gives n plus one copies of false. Counting zero twice would spoil uniqueness of the representation.
-/

def cirPower : Int → List Bool
  | .ofNat n => List.replicate n true
  | .negSucc n => List.replicate (n + 1) false

/-!
**Lemma 39.1 · Repeated steps.** The displacement of n copies of a fixed sign is n for the forward sign and minus n for the backward sign, interpreted as integers.

**Proof.** Induct on n. The empty word contributes zero. At a successor, expand one copy and substitute the induction hypothesis for the remaining copies. In the forward case add one to n, and in the backward case add minus one to minus n.
-/

theorem cirCopies (d : Bool) (n : Nat) :
    cirWind (List.replicate n d) = if d then (n : Int) else -(n : Int) := by
  induction n with
  | zero => cases d <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, cirWind, ih]
    cases d <;> simp [cirDelta] <;> omega

/-!
**Theorem 39.2 · Every code is attained.** The displacement of the normal word for k is k, for every integer k.

**Proof.** If k is represented by a natural, use Lemma 39.1 for forward copies. If it is represented by a negative successor, use the same lemma for one more backward copy than the natural stored in the constructor. These two cases exhaust the integers.
-/

theorem cirAttain (k : Int) : cirWind (cirPower k) = k := by
  cases k with
  | ofNat n => exact cirCopies true n
  | negSucc n =>
    rw [cirPower, cirCopies, Int.negSucc_eq]
    simp

/-!
**Exercise 39.3 · Connecting two heights.** Find a normal word taking a given height i to j, and prove that the integer specifying such a normal word is unique.

**Solution.** Use the normal word for j minus i. By the translation formula and Theorem 39.2 a word for k takes i to i plus k. That equals j precisely when k equals j minus i. This characterizes the code while leaving room for many unnormalized words.
-/

theorem cirHeights (i j k : Int) :
    cirRun cirShift (cirPower k) i = j ↔ k = j - i := by
  rw [cirTranslation, cirAttain]
  omega

/-!
## What counts as the same word?

Strict equality of lists is too fine. A forward step immediately followed by its reverse gives a two-entry list, visibly different from the empty list. Generate a relation by erasing adjacent opposite entries, allowing a common prefix, and closing under reflexivity, symmetry and transitivity. The erasing rule takes an arbitrary tail. The prefix rule adds one common sign at a time. Induction on a derivation in this relation gives one case for each justification of a change of record.
-/

inductive cirRel : List Bool → List Bool → Prop where
  | same (w) : cirRel w w
  | erase (d : Bool) (w) : cirRel (d :: (!d) :: w) w
  | prepend (d : Bool) {u v} : cirRel u v → cirRel (d :: u) (d :: v)
  | flip {u v} : cirRel u v → cirRel v u
  | chain {u v w} : cirRel u v → cirRel v w → cirRel u w

/-!
**Lemma 39.4 · Every reversible detector respects the relation.** If two words are related by cirRel, they act identically at every state for every isomorphism e.

**Proof.** Induct on the derivation, keeping the initial state free. Reflexivity gives identical runs. The erasing step is Lemma 37.2. For a common prefix sign, update the state and invoke the induction hypothesis there. Reversing a derivation reverses the equality of outputs. Joining derivations composes their equalities.
-/

theorem cirSound (e : Iso U U) {u v : List Bool} (h : cirRel u v) (a : U) :
    cirRun e u a = cirRun e v a := by
  induction h generalizing a with
  | same => rfl
  | erase d w => exact cirCancel e d w a
  | prepend d _ ih => exact ih (cirStep e d a)
  | flip _ ih => exact (ih a).symm
  | chain _ _ ih jk => exact (ih a).trans (jk a)

/-!
**Corollary 39.5 · Displacement survives cancellation.** Related words have the same displacement.

**Proof.** Specialize the previous lemma to the shift acting on integers and initial state zero. The translation formula identifies the two outputs with the two displacements.
-/

theorem cirInvariant {u v : List Bool} (h : cirRel u v) :
    cirWind u = cirWind v := by
  have test := cirSound cirShift h 0
  simpa only [cirTranslation, Int.zero_add] using test

/-!
**Exercise 39.6 · Distinct normal forms.** Show that two normal words are related precisely when their integer codes agree.

**Solution.** A derivation of the relation gives equal displacements by Corollary 39.5. Apply Theorem 39.2 twice to recover equality of the codes. Conversely equal codes specify identical words, so reflexivity supplies the derivation.
-/

theorem cirSeparate (i j : Int) :
    cirRel (cirPower i) (cirPower j) ↔ i = j := by
  constructor
  · intro h
    have k := cirInvariant h
    rwa [cirAttain, cirAttain] at k
  · intro h
    cases h
    exact .same _

/-!
# 40. Decoding and the fundamental group

We have a family of encoders, a family of decoders, and a calculation for every integer at the marked point. There is one essential calculation left. Start with an arbitrary loop, encode it, and decode the result. To show that the loop returns, resist the temptation to choose a word for it.

## The missing inverse

Work first in the higher theory. For every endpoint x and every path p from b to x, compare decode at x of encode at x of p with p. Path induction now applies, since the target varies over both x and p. At reflexivity the transport defining encode returns zero. The point computation for the decoder gives L at zero, which is reflexivity by definition. The required comparison is therefore itself reflexive. Specializing to x equal to b proves recovery for every loop.

In the opposite direction we already computed in Chapter 39 that encoding L(n) gives n. Thus the maps at b are mutual homotopy inverses. The loop type at b is equivalent to Z. In particular, any two paths between fixed loops agree. To see this last assertion directly, apply encode to the paths and use that Z is a set. Applying decode gives equality after the composite map. Naturality of the recovery homotopy identifies the original paths by composing at their ends with fixed comparison paths and cancelling, as in Exercise 7.3.

The fundamental group at b is the set truncation of the loop type, with product induced by path composition. Here the loop type is already a set. In general the truncation map on a set has an inverse induced by the identity into that set. One composite is the identity by the computation rule and the other by truncation induction, since its pointwise equality goal lies in a set and hence is a mere proposition. We can therefore calculate this group directly on loops.

The integer coordinate preserves multiplication. For any loop q, replace it by L of its code using the recovery comparison. Transport along this power acts on an arbitrary k by adding the code of q, by induction on the number of steps of either sign. To encode p followed by q, first transport zero along p, then transport the resulting integer along q. This gives the sum of the two codes. Reflexivity gives zero and reversal consequently gives negation. We have identified the fundamental group with the additive group of integers.

This proof shows why the point data of the constant and double traversal maps in Chapter 37 were insufficient. Their actions on the generator have codes zero and two. In particular a pointed comparison preserving these actions cannot exist.

## Normalization by local cancellation

For the discrete model we must still prove that the relation generated by local cancellation captures every equality of displacements. The key calculation puts a new sign in front of a normal word. If both have the same direction it lengthens the word. If they point in opposite directions a single cancellation suffices. At zero the sign chooses the new direction.

**Lemma 40.1 · One step of normalization.** Prepending d to the normal word for k gives a word related to the normal word for the contribution of d plus k.

**Proof.** For a nonnegative k and positive step one more positive copy is already normal. A negative step at zero starts a negative word. A negative step at a positive successor cancels the first positive copy, leaving the predecessor. For a negative k and negative step one more negative copy is already normal. A positive step at minus one erases both entries and leaves the empty word. At smaller negative values it cancels the first backward copy and leaves a negative word of length one less. These are all sign and boundary cases.
-/

theorem cirOneStep (d : Bool) (k : Int) :
    cirRel (d :: cirPower k) (cirPower (cirDelta d + k)) := by
  cases k with
  | ofNat n =>
    cases d
    · cases n with
      | zero => exact .same _
      | succ n =>
        have h : cirDelta false + Int.ofNat (n+1) = Int.ofNat n := by
          change -1 + ((n+1 : Nat) : Int) = (n : Int)
          omega
        rw [h, cirPower, List.replicate_succ]
        exact .erase false _
    · have h : cirDelta true + Int.ofNat n = Int.ofNat (n+1) := by
        change 1 + (n : Int) = ((n+1 : Nat) : Int)
        omega
      rw [h, cirPower, cirPower, List.replicate_succ]
      exact .same _
  | negSucc n =>
    cases d
    · have h : cirDelta false + Int.negSucc n = Int.negSucc (n+1) := by
        change -1 + Int.negSucc n = Int.negSucc (n+1)
        omega
      rw [h, cirPower, cirPower, List.replicate_succ (n := n+1)]
      exact .same _
    · cases n with
      | zero => exact .erase true []
      | succ n =>
        have h : cirDelta true + Int.negSucc (n+1) = Int.negSucc n := by
          change 1 + Int.negSucc (n+1) = Int.negSucc n
          omega
        rw [h, cirPower, List.replicate_succ]
        exact .erase true _

/-!
**Theorem 40.2 · Existence of normal form.** Every word is related to the normal word for its displacement.

**Proof.** Induct on the list of signs. The empty word is already the normal representative of zero. In the successor case normalize the tail by induction, retaining the leading sign with the prefix rule. Apply Lemma 40.1 to the new leading sign and the displacement of the tail. Transitivity gives the required relation because displacement itself obeys that recursion.
-/

theorem cirNormal (w : List Bool) : cirRel w (cirPower (cirWind w)) := by
  induction w with
  | nil => exact .same []
  | cons d w ih => exact .chain (.prepend d ih) (cirOneStep d (cirWind w))

/-!
**Corollary 40.3 · Classification of records.** Two words are related by local cancellation exactly when their displacements are equal.

**Proof.** The forward direction is Corollary 39.5. For the converse, normalize the first word. Use equality of displacements to identify this normal form with that of the second word. Follow the second normalization in reverse.
-/

theorem cirClassify (u v : List Bool) : cirRel u v ↔ cirWind u = cirWind v := by
  constructor
  · exact cirInvariant
  · intro equal
    have h := cirNormal u
    rw [equal] at h
    exact .chain h (.flip (cirNormal v))

/-!
**Exercise 40.4 · The universal test.** Prove that two words are related if and only if they give equal results in every reversible detector with state type in the lowest universe, for every initial state.

**Solution.** Lemma 39.4 gives one direction for arbitrary state types. For the converse choose the integer shift at zero. Equal results there give equality of displacements by the translation formula. Corollary 40.3 supplies the relation. A single infinite detector thus suffices for this particular universal statement.
-/

theorem cirAllTests (u v : List Bool) :
    cirRel u v ↔ ∀ (D : Type) (e : Iso D D) (a : D),
      cirRun e u a = cirRun e v a := by
  constructor
  · exact fun h _ e a => cirSound e h a
  · intro h
    exact (cirClassify u v).mpr ((cirObservers u v 0).mp (h Int cirShift 0)).1

/-!
## The quotient and its product

Form the quotient of the set of lists by cirRel. Send each class to the displacement of a representative, which is well defined by Corollary 39.5. In the other direction take the class of the normal word for an integer.
-/

def cirLoops := Quot cirRel

def cirClass (w : List Bool) : cirLoops := Quot.mk cirRel w

def cirIndex : cirLoops → Int :=
  Quot.lift cirWind (fun _ _ h => cirInvariant h)

def cirRepresent (k : Int) := cirClass (cirPower k)

/-!
**Theorem 40.5 · Integer coordinates on the quotient.** The index and representative maps are inverse, so they specify an isomorphism from the quotient of words to the integers.

**Proof.** To check the composite on classes use quotient induction. On a representative w the return class is the class of its normal word. Theorem 40.2 and quotient soundness identify this class with the original one. For the composite on integers use Theorem 39.2.
-/

theorem cirCoordinates :
    ∃ e : Iso cirLoops Int, e.go = cirIndex ∧ e.back = cirRepresent := by
  refine ⟨⟨cirIndex,cirRepresent,?_,cirAttain⟩,rfl,rfl⟩
  intro q
  induction q using Quot.ind with
  | _ w => exact Quot.sound (.flip (cirNormal w))

/-!
Use the integer coordinates to define a product of classes by representing the sum of their indices. It is worth checking that this definition gives the desired operation on actual records.
-/

def cirMultiply (a b : cirLoops) := cirRepresent (cirIndex a + cirIndex b)

/-!
**Exercise 40.6 · Checking multiplication.** Show that multiplying the classes of u and v gives the class of their concatenation.

**Solution.** The product is represented by the normal word for the sum of the displacements. By Lemma 38.2 that sum is the displacement of the concatenation. Apply normalization to the concatenation and pass to the quotient in the reverse direction.
-/

theorem cirProduct (u v : List Bool) :
    cirMultiply (cirClass u) (cirClass v) = cirClass (u ++ v) := by
  change cirClass (cirPower (cirWind u + cirWind v)) = _
  rw [← cirAdditive]
  exact Quot.sound (.flip (cirNormal _))

/-!
**Exercise 40.7 · Why can we exchange the words?** Show that u followed by v and v followed by u always give the same class. Exhibit two words for which the corresponding lists differ.

**Solution.** The two displacements agree by Lemma 38.2 and commutativity of addition. Apply classification and quotient soundness. For distinct lists take a single positive and a single negative sign in opposite orders. Their first entries differ. The conclusion about classes follows from the calculation in one generator and would need a new argument for several generators.
-/

theorem cirExchange (u v : List Bool) :
    cirClass (u ++ v) = cirClass (v ++ u) ∧
    ([true] ++ [false] : List Bool) ≠ [false] ++ [true] := by
  constructor
  · apply Quot.sound
    apply (cirClassify _ _).mpr
    rw [cirAdditive, cirAdditive, Int.add_comm]
  · decide

/-!
# 41. Monodromy and sections

Take a family of sets over the circle. Going around the chosen generator and transporting an entry gives a permutation e of the set over b. This operation is called monodromy. Every permutation of a small set can occur in this way under the assumptions of Chapter 38. Apply circle recursion to the set and the universe path supplied by univalence, just as we did for successor.

A section would have to specify an entry a at b which agrees with itself after transport around l. Thus a is a fixed point of e. Conversely the dependent eliminator for the circle takes precisely that entry and the fixed point comparison as input and produces a section. These implications give an existence criterion. They do not require a choice of path from b to each point of the circle.

What about a map between two such families? Let the two permutations be e and d, and let f be the proposed function on the fiber over b. Transport around l in the family of functions sends f to the function taking y to d applied to f of the backward image of y under e. This follows by the same function transport calculation as in Chapter 39, now using d in the codomain. Equality with f is equivalent to f after e being d after f. Evaluate at e of a to get necessity. For sufficiency use the condition at the backward image of y and cancel. We call this the equivariance condition.

## The action of integers

Given a reversible detector e, let the integer k act by running the normal word for k. The result at a is the point of its orbit labelled by k. This gives a way to describe the effect of any recorded journey with a single parameter.
-/

def cirAct (e : Iso U U) (k : Int) (a : U) := cirRun e (cirPower k) a

def cirEquivariant {V : Type v} (e : Iso U U) (d : Iso V V)
    (f : U → V) : Prop :=
  ∀ a, f (e.go a) = d.go (f a)

/-!
**Theorem 41.1 · Action law.** The integer zero acts as the identity, and acting first by i and then by j gives the action of i plus j.

**Proof.** The normal word for zero is empty. The concatenation of the normal words for i and j has displacement i plus j by Lemma 38.2 and Theorem 39.2. This equals the displacement of the normal word for the sum. By classification the records are related, and Lemma 39.4 identifies their actions. Split the concatenation by Lemma 37.1.
-/

theorem cirActionLaw (e : Iso U U) (i j : Int) (a : U) :
    cirAct e 0 a = a ∧ cirAct e (i+j) a = cirAct e j (cirAct e i a) := by
  refine ⟨rfl, ?_⟩
  have h : cirRel (cirPower (i+j)) (cirPower i ++ cirPower j) := by
    apply (cirClassify _ _).mpr
    rw [cirAdditive, cirAttain, cirAttain, cirAttain]
  exact (cirSound e h a).trans (cirJoin e _ _ a)

/-!
**Exercise 41.2 · Testing one step.** Show that the equivariance condition for the forward generators also implies commutation with the backward generators.

**Solution.** Evaluate forward equivariance at the backward image of a. Apply the backward map of d to this equality. Its right side reduces by the left inverse law for d. On the left side cancel the forward map of e after its backward map. Reverse the resulting equality.
-/

theorem cirBackwards {V : Type v} (e : Iso U U) (d : Iso V V) (f : U → V)
    (h : cirEquivariant e d f) (a : U) :
    f (e.back a) = d.back (f a) := by
  have k := congrArg d.back (h (e.back a))
  rw [e.right, d.left] at k
  exact k.symm

/-!
**Proposition 41.3 · Equivariance along a record.** If f commutes with the two forward generators, applying f after running any word in the first detector yields the same state as running that word in the second detector starting at the image under f.

**Proof.** Induct on the word with the initial state arbitrary. The empty case is reflexive. For a leading sign, use the induction hypothesis on the tail at the updated state. Pass f through the first step by the given condition for a positive sign and by Exercise 41.2 for a negative sign.
-/

theorem cirEquivRun {V : Type v} (e : Iso U U) (d : Iso V V) (f : U → V)
    (h : cirEquivariant e d f) (w : List Bool) (a : U) :
    f (cirRun e w a) = cirRun d w (f a) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    have step : f (cirStep e b a) = cirStep d b (f a) := by
      cases b
      · exact cirBackwards e d f h a
      · exact h a
    exact (ih _).trans (congrArg (cirRun d w) step)

/-!
## A free choice at zero

Try to give an equivariant function from the integer shift into the detector e. The value at one must be the forward image of the value at zero. Its value at minus one must be the backward image. All the other values are obtained by continuing these recurrences. There is no condition back at zero because the integer shift never returns to zero after a nonzero displacement.

**Theorem 41.4 · Evaluation at zero.** For every a in U there is a unique equivariant function from the integer shift to e taking zero to a.

**Proof.** Send k to the action of k on a. The action law with j equal to one proves equivariance, and the empty word gives the requested value at zero. For uniqueness take another equivariant function g. In the shift, running the normal word for k from zero gives k. Pass g through that word using Proposition 41.3 and replace its initial value by a. This proves equality at k. Function extensionality finishes the proof.
-/

theorem cirFreeOrbit (e : Iso U U) (a : U) :
    ∃ f : Int → U, cirEquivariant cirShift e f ∧ f 0 = a ∧
      ∀ g, cirEquivariant cirShift e g → g 0 = a → g = f := by
  refine ⟨fun k => cirAct e k a, ?_, rfl, ?_⟩
  · intro k
    exact (cirActionLaw e k 1 a).2
  · intro g hg h0
    funext k
    have h := cirEquivRun cirShift e g hg (cirPower k) 0
    rw [cirTranslation, cirAttain, Int.zero_add, h0] at h
    exact h

/-!
**Corollary 41.5 · Symmetries of the integer cover.** A function from the integers to themselves commutes with successor precisely when it translates each k by its value at zero.

**Proof.** Apply Proposition 41.3 to the normal word for k with starting height zero. The two runs in the integer cover end at k and at the initial value of the function plus k, respectively. Conversely if the translation formula holds, computing at k plus one and reassociating addition proves commutation.
-/

theorem cirDeck (f : Int → Int) :
    cirEquivariant cirShift cirShift f ↔ ∀ k, f k = f 0 + k := by
  constructor
  · intro h k
    have run := cirEquivRun cirShift cirShift f h (cirPower k) 0
    rw [cirTranslation, cirTranslation, cirAttain, Int.zero_add] at run
    exact run
  · intro h k
    change f (k+1) = f k + 1
    rw [h (k+1), h k, Int.add_assoc]

/-!
**Exercise 41.6 · Fixed for one step or for all?** Prove that an entry a fixed by the forward map of e is fixed by the action of every recorded word, and conversely.

**Solution.** Apply the backward map to the given fixed point equality and use the left inverse law. This determines the backward step at a as well. Induct on the list of signs. Either leading step leaves a unchanged and the remaining list fixes it by induction. For the converse use the word containing just a positive sign.
-/

theorem cirFixed (e : Iso U U) (a : U) :
    e.go a = a ↔ ∀ w, cirRun e w a = a := by
  constructor
  · intro h w
    have inv : e.back a = a := (congrArg e.back h).symm.trans (e.left a)
    induction w with
    | nil => rfl
    | cons b w ih =>
      have step : cirStep e b a = a := by
        cases b
        · exact inv
        · exact h
      rw [cirRun, step, ih]
  · exact fun h => h [true]

/-!
**Exercise 41.7 · Where the putative section breaks.** A proposed section of the integer cover chooses a height at b and tries to extend it around the generator. Show that no choice of height meets the required condition. Explain why this is compatible with Theorem 41.4.

**Solution.** The compatible heights would satisfy k plus one equal to k, which is impossible by integer cancellation. Theorem 41.4 instead allows a function whose value changes whenever the input height changes. For example the identity map of the integers is equivariant for the shift in both source and target. It is the domain action that distinguishes the two problems.
-/

theorem cirNoSection :
    (¬ ∃ k, cirShift.go k = k) ∧ cirEquivariant cirShift cirShift id := by
  constructor
  · rintro ⟨k,h⟩
    change k + 1 = k at h
    omega
  · exact fun _ => rfl

/-!
# 42. Finite covers and winding

Mark m positions on a dial, with m positive. A positive turn of the circle advances the pointer one position. Each visit to the marked basepoint records a position. When will the pointer return to its initial setting? Which dials can be read from the information on another dial? These questions are about covers over the same base circle, so compatibility with the generator matters as much as the sizes of the fibers.

Take the set of representatives consisting of the integers r with zero at most r and r strictly less than m. Reduction sends k to its Euclidean remainder modulo m, written k % m. Positivity of m gives exactly the two bounds required for a representative. We use the elementary remainder laws in Lean's integer library. In particular reducing a representative again leaves it unchanged, and adding or subtracting after an intermediate reduction gives the same remainder as delaying that reduction.
-/

def cirSheet (m : Int) := {r : Int // 0 ≤ r ∧ r < m}

def cirReduce {m : Int} (hm : 0 < m) (k : Int) : cirSheet m :=
  ⟨k % m, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩

/-!
**Lemma 42.1 · Returning to a representative.** Reducing the underlying integer of a sheet yields the original sheet.

**Proof.** The bounds stored in the sheet place its underlying integer in the defining interval for remainders. Hence its remainder equals itself. The bound certificates are proofs, so equality of underlying integers identifies the sheets.
-/

theorem cirInRange {m : Int} (hm : 0 < m) (x : cirSheet m) :
    cirReduce hm x.val = x := by
  exact Subtype.ext (Int.emod_eq_of_lt x.property.1 x.property.2)

/-!
## Rotation as a quotient of translation

Define a rotation by adding one and reducing. Its inverse subtracts one and reduces. The inverse laws follow by removing the intermediate reduction, cancelling the two changes and applying Lemma 42.1. In particular, when the pointer passes through zero in the backward direction it arrives at m minus one. The remainder convention handles this boundary without a special branch.
-/

def cirRotate {m : Int} (hm : 0 < m) : Iso (cirSheet m) (cirSheet m) where
  go x := cirReduce hm (x.val + 1)
  back x := cirReduce hm (x.val - 1)
  left x := by
    change cirReduce hm ((x.val + 1) % m - 1) = x
    apply Subtype.ext
    change ((x.val + 1) % m - 1) % m = x.val
    rw [Int.emod_sub_emod, Int.add_sub_cancel]
    exact congrArg Subtype.val (cirInRange hm x)
  right x := by
    apply Subtype.ext
    change ((x.val - 1) % m + 1) % m = x.val
    rw [Int.emod_add_emod, Int.sub_add_cancel]
    exact congrArg Subtype.val (cirInRange hm x)

/-!
**Lemma 42.2 · Reduction is equivariant.** Reduction modulo m takes the integer shift to the rotation on m sheets.

**Proof.** At k the two procedures yield the remainder of k plus one and the remainder of the remainder of k plus one. Removing the intermediate reduction identifies their integer entries. The two sheets then agree by subtype equality.
-/

theorem cirReductionLaw {m : Int} (hm : 0 < m) :
    cirEquivariant cirShift (cirRotate hm) (cirReduce hm) := by
  intro k
  exact Subtype.ext (Int.emod_add_emod k m 1).symm

/-!
**Theorem 42.3 · Finite lifting formula.** A word w starting at sheet x ends at the reduction of the integer x plus the displacement of w.

**Proof.** Apply Proposition 41.3 to the equivariant reduction map and start the integer run at the representative of x. Replace the initial reduction by x using Lemma 42.1. Apply the translation formula to the integer run. Reading the equality from right to left gives the result.
-/

theorem cirFiniteLift {m : Int} (hm : 0 < m) (w : List Bool) (x : cirSheet m) :
    cirRun (cirRotate hm) w x = cirReduce hm (x.val + cirWind w) := by
  have h := cirEquivRun _ _ _ (cirReductionLaw hm) w x.val
  rw [cirTranslation, cirInRange] at h
  exact h.symm

/-!
**Theorem 42.4 · Closing criterion.** The lift of w from x closes on the same sheet exactly when m divides the displacement of w.

**Proof.** By the finite lifting formula the final representative is congruent to the initial representative plus the displacement. Compare it with the reduction of the initial representative. Two integers have equal remainders precisely when their difference has zero remainder. In our case the difference is the displacement. The zero remainder test is divisibility by m, independent of x.
-/

theorem cirClosed {m : Int} (hm : 0 < m) (w : List Bool) (x : cirSheet m) :
    cirRun (cirRotate hm) w x = x ↔ m ∣ cirWind w := by
  rw [cirFiniteLift]
  have same : ∀ a b : cirSheet m, a = b ↔ a.val = b.val :=
    fun _ _ => ⟨congrArg Subtype.val, Subtype.ext⟩
  rw [same]
  change (x.val + cirWind w) % m = x.val ↔ _
  conv => lhs; rhs; rw [← Int.emod_eq_of_lt x.property.1 x.property.2]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  have h : x.val + cirWind w - x.val = cirWind w := by omega
  rw [h]

/-!
**Exercise 42.5 · Reaching a chosen sheet.** Find an explicit word joining any initial sheet x to any target sheet y on the same dial. Is it necessary to travel only forward?

**Solution.** Use the normal word for the difference of the representatives, target minus source. Its displacement equals that difference by Theorem 39.2. Adding the difference to the initial representative gives the target representative, already in the required interval. The word uses backward steps when the difference is negative. Adding m to a negative difference would also supply a forward itinerary with the same remainder.
-/

theorem cirReach {m : Int} (hm : 0 < m) (x y : cirSheet m) :
    cirRun (cirRotate hm) (cirPower (y.val - x.val)) x = y := by
  rw [cirFiniteLift, cirAttain]
  have h : x.val + (y.val - x.val) = y.val := by omega
  rw [h, cirInRange]

/-!
## Which dial determines another?

A reading rule from m sheets to n sheets must commute with rotation. For instance, a six-position dial can give a three-position reading by reduction. A four-position dial has more positions than a three-position dial, yet it loses information needed for that reading. The obstruction is visible on the journey that closes after one complete circuit of the first dial.

**Proposition 42.6 · A necessary period.** If an equivariant function from the m-sheet rotation to the n-sheet rotation exists, n divides m.

**Proof.** Choose the starting sheet represented by zero on the first dial. The word for m has displacement m, so its lift on the first dial closes. Apply the equivariant function to this equation and pass it through the itinerary. The lift on the second dial closes at the image of the chosen point. The closing criterion there forces n to divide m.
-/

theorem cirNecessary {m n : Int} (hm : 0 < m) (hn : 0 < n)
    (f : cirSheet m → cirSheet n)
    (h : cirEquivariant (cirRotate hm) (cirRotate hn) f) : n ∣ m := by
  let x := cirReduce hm 0
  have start := (cirClosed hm (cirPower m) x).mpr
    (by rw [cirAttain]; exact Int.dvd_refl m)
  have finish := cirEquivRun _ _ _ h (cirPower m) x
  rw [start] at finish
  have divides := (cirClosed hn (cirPower m) (f x)).mp finish.symm
  rwa [cirAttain] at divides

/-!
**Lemma 42.7 · Forgetting an intermediate dial.** For n dividing m, reducing an integer modulo m and then modulo n gives just its remainder modulo n.

**Proof.** The remainder modulo m and the original integer have equal remainders modulo m by idempotence. Hence their difference is divisible by m. Transitivity of divisibility makes it divisible by n. Apply the equality of remainders test in the other direction at n.
-/

theorem cirNested {m n : Int} (h : n ∣ m) (k : Int) :
    k % m % n = k % n := by
  have first : m ∣ k % m - k := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.emod_emod k m
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  exact Int.dvd_trans h first

/-!
**Theorem 42.8 · Comparing cyclic covers.** An equivariant function from the m-sheet dial to the n-sheet dial exists exactly when n divides m.

**Proof.** Necessity is Proposition 42.6. For sufficiency, reduce the source representative modulo n. If we first rotate on the source, Lemma 42.7 removes the intermediate reduction modulo m. If we first reduce and then rotate on the target, the intermediate reduction modulo n disappears by the remainder law for addition. Both sides give the remainder of the original representative plus one modulo n.
-/

theorem cirDialMap {m n : Int} (hm : 0 < m) (hn : 0 < n) :
    (∃ f, cirEquivariant (cirRotate hm) (cirRotate hn) f) ↔ n ∣ m := by
  constructor
  · rintro ⟨f, h⟩
    exact cirNecessary hm hn f h
  · intro h
    refine ⟨fun x => cirReduce hn x.val, ?_⟩
    intro x
    apply Subtype.ext
    change (x.val + 1) % m % n = (x.val % n + 1) % n
    rw [cirNested h, Int.emod_add_emod]

/-!
**Exercise 42.9 · Four, six and three.** Decide whether a three-position reading exists from each of the four-position and six-position dials. Explain why counting positions alone could lead to a wrong answer.

**Solution.** Three divides six but fails to divide four. By Theorem 42.8 only the six-position dial allows the required reading. On the four-position dial the word for four returns to its starting position, while on the three-position dial the same word advances one place. No assignment to the initial position repairs that failure.
-/

theorem cirTwoDials :
    (∃ f, cirEquivariant (cirRotate (m := 6) (by decide))
      (cirRotate (m := 3) (by decide)) f) ∧
    ¬ ∃ f, cirEquivariant (cirRotate (m := 4) (by decide))
      (cirRotate (m := 3) (by decide)) f := by
  rw [cirDialMap, cirDialMap]
  decide

/-!
**Exercise 42.10 · The three-position detector.** Two recorded journeys have displacements minus five and seven. Prove that the same initial sheet on a three-position dial gives the same final position for both journeys, but starting at zero in the integer cover distinguishes them.

**Solution.** The two displacements differ by twelve, a multiple of three. Adding the initial representative to each therefore gives equal remainders modulo three. By contrast addition to zero in the integer cover returns the distinct integers themselves. The finite cover remembers a residue of the code and its loss of information can be measured exactly.
-/

theorem cirResidueTest (u v : List Bool) (hu : cirWind u = -5)
    (hv : cirWind v = 7) (x : cirSheet 3) :
    cirRun (cirRotate (by decide)) u x = cirRun (cirRotate (by decide)) v x ∧
    cirRun cirShift u 0 ≠ cirRun cirShift v 0 := by
  constructor
  · rw [cirFiniteLift, cirFiniteLift, hu, hv]
    apply Subtype.ext
    change (x.val + -5) % 3 = (x.val + 7) % 3
    omega
  · rw [cirTranslation, cirTranslation, hu, hv]
    decide

/-!
# 43. When an isomorphism identifies objects

A library stores diagrams in a category. Two diagrams may have isomorphic values at every vertex, yet changing one vertex by an automorphism can alter the arrows attached to it. Keeping one representative of each object up to isomorphism does little to settle what happens to those arrows. We need an account of object identity that also says how to transport morphisms.

## Three levels of comparison

A precategory consists of a type of objects, a set of morphisms for each ordered pair of objects, identity morphisms and an associative composition with two unit laws. A morphism need not have an inverse. An isomorphism is a morphism equipped with an inverse and the two inverse laws. A path of objects gives an isomorphism by path induction, sending reflexivity to the identity isomorphism. A univalent category is a precategory for which this particular comparison is an equivalence at every pair of objects.

In intensional type theory the object type need not be a set. The isomorphisms between fixed objects do form a set. They consist of a pair of elements of hom sets with proposition-valued equations. Thus in a univalent category the paths between objects form sets, but they can carry information. A skeletal category in ordinary set-based mathematics merely requires that isomorphic objects be equal. The requirement says nothing about the isomorphism witnessing this fact.

We shall use two settings explicitly. The following Lean calculations use ordinary equality and small Lean types for objects and morphisms. Later we return to intensional paths to explain the general completion theorem. A central question for the Lean calculation is which categories can pass the univalence test when object equality is proof irrelevant.

As in Chapter 20, composition is written in traversal order. The two laws on an isomorphism say what happens to the source and target respectively.
-/

structure CatData (X : Type) where
  Hom : X → X → Type
  unit : (a : X) → Hom a a
  seq : {a b c : X} → Hom a b → Hom b c → Hom a c
  start : ∀ {a b} (p : Hom a b), seq (unit a) p = p
  finish : ∀ {a b} (p : Hom a b), seq p (unit b) = p
  assoc : ∀ {a b c d} (p : Hom a b) (q : Hom b c) (r : Hom c d),
    seq (seq p q) r = seq p (seq q r)

variable {X Y Z : Type} {C : CatData X} {a b c : X}

structure CatIsom (C : CatData X) (a b : X) where
  fwd : C.Hom a b
  rev : C.Hom b a
  outBack : C.seq fwd rev = C.unit a
  backOut : C.seq rev fwd = C.unit b

def catIdIso (C : CatData X) (a : X) : CatIsom C a a :=
  ⟨C.unit a, C.unit a, C.start _, C.start _⟩

def catFromEq (C : CatData X) (h : a = b) : CatIsom C a b := by
  cases h
  exact catIdIso C a

/-!
**Lemma 43.1 · An inverse is forced.** Isomorphisms with the same forward morphism agree.

**Proof.** Follow the first inverse by the identity of the source. Replace that identity by the second forward morphism followed by its inverse. Reassociate and replace the second forward morphism by the first. The first inverse followed by its own forward morphism now cancels, leaving the second inverse. The forward and reverse morphism fields therefore agree. The remaining fields are proofs of propositions.
-/

theorem catIsomExt (p q : CatIsom C a b) (h : p.fwd = q.fwd) : p = q := by
  have k : p.rev = q.rev := by
    calc
      p.rev = C.seq p.rev (C.unit a) := (C.finish _).symm
      _ = C.seq p.rev (C.seq q.fwd q.rev) := by rw [q.outBack]
      _ = C.seq (C.seq p.rev p.fwd) q.rev := by rw [C.assoc, h]
      _ = q.rev := by rw [p.backOut, C.start]
  cases p
  cases q
  cases h
  cases k
  rfl

/-!
## The test with proposition-valued equality

In the code below PLift packages a proof as an element of a small type. This lets us reuse the two-sided isomorphism record for the comparison. Packaging proofs preserves their uniqueness. The skeletal condition and the uniqueness of parallel isomorphisms will emerge as separate consequences.
-/

def catSkeletal (C : CatData X) : Prop :=
  ∀ a b, CatIsom C a b → a = b

def catNative (C : CatData X) : Prop :=
  ∀ a b, ∃ e : Iso (PLift (a = b)) (CatIsom C a b),
    ∀ h, e.go h = catFromEq C h.down

/-!
**Proposition 43.2 · A consequence for objects.** A category passing the native test is skeletal.

**Proof.** For a given isomorphism apply the backward comparison at its two endpoints. Project the resulting lifted proof to obtain their equality.
-/

theorem catNativeSkeletal (h : catNative C) : catSkeletal C := by
  intro x y p
  obtain ⟨e,_⟩ := h x y
  exact (e.back p).down

/-!
**Proposition 43.3 · A consequence for arrows.** If the native test holds, any two parallel isomorphisms are equal.

**Proof.** Apply the backward comparison to both isomorphisms. The results contain proofs of the same proposition, so they agree. Applying the forward comparison and using the right inverse law gives equality of the original isomorphisms. The step using proof irrelevance concerns object equality and cannot be repeated for arbitrary intensional object paths.
-/

theorem catNativeUnique (h : catNative C) (p q : CatIsom C a b) :
    p = q := by
  obtain ⟨e,_⟩ := h a b
  have w : e.back p = e.back q := Subsingleton.elim _ _
  exact (e.right p).symm.trans ((congrArg e.go w).trans (e.right q))

/-!
**Exercise 43.4 · Reassemble the test.** Suppose the category is skeletal and any two parallel isomorphisms agree. Show that the native comparison is invertible.

**Solution.** Use the canonical comparison as forward map. Given an isomorphism, lift the equality supplied by skeletality to define the backward map. The left inverse equation holds by proof irrelevance. The right one holds by the assumed uniqueness of isomorphisms. This argument imposes no restrictions on noninvertible arrows.
-/

theorem catNativeBuild (s : catSkeletal C)
    (u : ∀ a b (p q : CatIsom C a b), p = q) : catNative C := by
  intro x y
  exact ⟨⟨fun h => catFromEq C h.down, fun p => ⟨s x y p⟩,
    fun _ => Subsingleton.elim _ _, fun _ => u x y _ _⟩, fun _ => rfl⟩

/-!
## A skeletal obstruction

Forget the inverse operation of the one-object Boolean groupoid of Chapter 27 while retaining its composition. The remaining data form a category. We can still produce isomorphisms there by exhibiting the forgotten inverses.
-/

def catBits : CatData Unit where
  Hom _ _ := Iso Bool Bool
  unit _ := grpId Bool
  seq := grpSeq
  start p := (grpIsoLaws p (grpId _) (grpId _)).1
  finish p := (grpIsoLaws p (grpId _) (grpId _)).2.1
  assoc p q r := (grpIsoLaws p q r).2.2

def catBitIso (p : Iso Bool Bool) : CatIsom catBits () () :=
  ⟨p, grpInv p, (grpIsoReturns p).1, (grpIsoReturns p).2⟩

/-!
**Counterexample 43.5 · One object can be too few.** The category of Boolean permutations with one object is skeletal but fails the native comparison test.

**Proof.** Objects agree by uniqueness in Unit. If the comparison were invertible, the identity and swap isomorphisms at the single object would agree by Proposition 43.3. Evaluating their forward permutations at false gives distinct Booleans.
-/

theorem catOneObject : catSkeletal catBits ∧ ¬ catNative catBits := by
  constructor
  · intro x y _
    exact Subsingleton.elim x y
  · intro h
    have e := catNativeUnique h (catBitIso (grpId Bool)) (catBitIso grpSwap)
    have k : false = true :=
      congrArg (fun p : CatIsom catBits () () => p.fwd.go false) e
    cases k

/-!
**Exercise 43.6 · Transport on a hom set.** If h identifies a with b and f goes from a to c, show that changing the domain of f along h amounts to precomposing with the inverse of the comparison isomorphism. Why does the inverse occur?

**Solution.** The new domain is b. To apply f we must first return from b to a. Induct on the varying endpoint b and h. Transport at reflexivity gives f, while the inverse comparison is the identity of a. The left unit law gives the equality. The same induction works for intensional paths because we allowed the endpoint to vary.
-/

theorem catMoveDomain (C : CatData X) (h : a = b) (f : C.Hom a c) :
    move (fun x => C.Hom x c) h f = C.seq (catFromEq C h).rev f := by
  cases h
  exact (C.start f).symm

/-!
# 44. Yoneda and the use of all probes

How can we represent an object using only sets? Choosing the set of elements of an object is seldom an intrinsic option in a category. Instead take one set for each possible source x, the set of ways to map x into the object. A change of source acts by precomposition. The resulting family has enough structure to reconstruct every morphism between the original objects.

## Contravariance

A presheaf of sets on C assigns a set P x to each object x. An arrow f from a to b supplies a restriction function taking a value at b back to a. Restricting along an identity leaves a value unchanged. For a composite, restrict along the last arrow first. A natural transformation acts on each of the sets separately and commutes with all restrictions.

Chapter 25 used covariant representables. There we could move from the end of a diary to a later endpoint. Here the probe is placed at the beginning of an arrow, so restriction reverses direction. For a general category there is no inverse to use if we get this orientation wrong.
-/

structure CatPresheaf (C : CatData X) where
  val : X → Type
  pull : {a b : X} → C.Hom a b → val b → val a
  ident : ∀ {a} (x : val a), pull (C.unit a) x = x
  chain : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c) (x : val c),
    pull (C.seq f g) x = pull f (pull g x)

structure CatNat (P Q : CatPresheaf C) where
  app : (a : X) → P.val a → Q.val a
  law : ∀ {a b} (f : C.Hom a b) (x : P.val b),
    app a (P.pull f x) = Q.pull f (app b x)

def catRep (C : CatData X) (b : X) : CatPresheaf C where
  val a := C.Hom a b
  pull f p := C.seq f p
  ident p := C.start p
  chain f g p := C.assoc f g p

/-!
**Lemma 44.1 · Extensionality for natural transformations.** If all component functions of two transformations agree pointwise, the transformations agree.

**Proof.** Function extensionality first identifies the functions at each object and then the families of functions. After substituting this equality the naturality fields prove the same proposition. Proof irrelevance identifies them.
-/

theorem catNatExt {P Q : CatPresheaf C} (s t : CatNat P Q)
    (h : ∀ x u, s.app x u = t.app x u) : s = t := by
  have e := funext (fun x => funext (h x))
  cases s
  cases t
  cases e
  rfl

/-!
## Determination by the generic probe

The presheaf represented by b assigns to x the morphisms from x to b. At b itself there is a distinguished element, the identity of b. Any probe f into b is its restriction along f, by the right unit law. This single observation does most of the work.

**Theorem 44.2 · The evaluation equation.** If t maps the presheaf represented by b naturally to P, its value on any f from a to b is the restriction along f of its value on the identity of b.

**Proof.** Apply naturality at f with input the identity of b. On the representable side this restricts to f followed by the identity of b, which reduces to f by the right unit law. The presheaf side already has the desired form.
-/

theorem catGeneric (P : CatPresheaf C) (t : CatNat (catRep C b) P)
    (f : C.Hom a b) :
    t.app a f = P.pull f (t.app b (C.unit b)) := by
  have h := t.law f (C.unit b)
  change t.app a (C.seq f (C.unit b)) = _ at h
  rw [C.finish] at h
  exact h

/-!
Given an element v of P at b, form the transformation that sends a probe f to the restriction of v along f. Naturality is precisely the composition law for P. Thus the formula forced by the evaluation equation always defines a transformation.
-/

def catInduce (P : CatPresheaf C) (v : P.val b) :
    CatNat (catRep C b) P where
  app _ f := P.pull f v
  law f g := P.chain f g v

/-!
**Theorem 44.3 · The presheaf Yoneda lemma.** Evaluation on the identity of b is an isomorphism from the set of natural transformations out of the representable at b into P to the set P at b.

**Proof.** Use the induction formula above as inverse. Reconstructing a transformation from its value returns it by the evaluation equation and extensionality of transformations. Evaluating the transformation constructed from v returns v by the identity law for restriction. No choice of elements from other fibers is involved.
-/

theorem catYoneda (P : CatPresheaf C) (b : X) :
    ∃ e : Iso (CatNat (catRep C b) P) (P.val b),
      ∀ t, e.go t = t.app b (C.unit b) := by
  refine ⟨⟨fun t => t.app b (C.unit b), catInduce P, ?_, P.ident⟩,
    fun _ => rfl⟩
  intro t
  exact catNatExt _ _ (fun _ f => (catGeneric P t f).symm)

/-!
**Exercise 44.4 · Naturality in the presheaf.** Given a transformation from P to Q, compare applying it after restricting the element v with inducing a transformation from its value at v.

**Solution.** At a probe f, induction from v restricts v along f. Applying the transformation at the source gives the left side of its naturality law. The right side first applies the transformation at b and then restricts, which is induction from the transformed element.
-/

theorem catInduceMap {P Q : CatPresheaf C} (s : CatNat P Q)
    (v : P.val b) (f : C.Hom a b) :
    s.app a ((catInduce P v).app a f) =
      (catInduce Q (s.app b v)).app a f := by
  exact s.law f v

/-!
## The embedding

An arrow from b to c gives a transformation between the corresponding representables by postcomposition. This is induction applied to the presheaf represented by c and the given arrow as element at b. On identities the right unit law gives the identity transformation. For two arrows associativity gives the composite transformation. Thus the construction is a functor, a mapping on objects and arrows preserving identities and composites. It is called the Yoneda embedding.
-/

def catPost (f : C.Hom a b) : CatNat (catRep C a) (catRep C b) :=
  catInduce (catRep C b) f

/-!
**Proposition 44.5 · Full faithfulness.** Every natural transformation between two representables is postcomposition by a unique arrow between the representing objects.

**Proof.** Take its value on the identity at the first object. The evaluation equation and extensionality identify the transformation with postcomposition by this arrow. If another arrow worked, evaluation on the same identity would recover that arrow by the left unit law. It must therefore be the chosen one.
-/

theorem catEmbedding (t : CatNat (catRep C a) (catRep C b)) :
    ∃ f : C.Hom a b, catPost f = t ∧ ∀ g, catPost g = t → g = f := by
  refine ⟨t.app a (C.unit a), ?_, ?_⟩
  · exact catNatExt _ _ (fun _ p => (catGeneric _ t p).symm)
  · intro g h
    rw [← h]
    exact (C.start g).symm

/-!
**Exercise 44.6 · Recover an inverse.** Suppose postcomposition by f followed by postcomposition by g returns every probe of the source, and the reverse process returns every probe of the target. Construct an isomorphism with forward arrow f and reverse arrow g.

**Solution.** In the first law take the identity probe of the source. Removing the initial identity from the composite gives f followed by g equal to the identity. Apply the second law to the identity of the target in the same way. These are exactly the two certificates required. Combined with fullness this shows how an isomorphism of representables recovers an isomorphism of their representing objects.
-/

theorem catRecoverIso (f : C.Hom a b) (g : C.Hom b a)
    (h : ∀ x (p : C.Hom x a), C.seq (C.seq p f) g = p)
    (k : ∀ x (p : C.Hom x b), C.seq (C.seq p g) f = p) :
    ∃ e : CatIsom C a b, e.fwd = f ∧ e.rev = g := by
  refine ⟨⟨f,g,?_,?_⟩, rfl, rfl⟩
  · simpa only [C.start] using h a (C.unit a)
  · simpa only [C.start] using k b (C.unit b)

/-!
## Why the entire presheaf matters

The proof used all probes, including the identity at the object under study, as well as compatibility under precomposition. If we keep just the sizes of the sets of probes, the two permutations of a bit already give a warning. They induce different transformations of the same representable in the category of Chapter 43. Evaluation at the identity distinguishes them. No list of cardinalities changes when we replace one transformation by the other.
-/

/-!
# 45. Thin categories and indistinguishable objects

In a catalogue of specifications, say that x refines y when every requirement of y follows from the requirements of x. Refinement is reflexive and transitive. Two differently written specifications may refine each other. If the reader can ask only questions about refinement, the two specifications have the same effect. We now construct a category in which this observational agreement can be calculated exactly.

## Preorders as categories

A preorder on a set X is a reflexive and transitive relation. Write x below y for its assertion at x and y. A partial order adds antisymmetry, which says that mutual comparison gives equality. A category is thin if between any two objects there is at most one morphism. A preorder gives a thin category by taking the arrows from x to y to be proofs that x is below y. Identities come from reflexivity and composition from transitivity. Since all parallel arrows agree, the three category laws hold. The following code uses PLift so that a proof can serve as a morphism in the small hom sets of Chapter 43.
-/

structure CatPre (X : Type) where
  rel : X → X → Prop
  stay : ∀ x, rel x x
  pass : ∀ {x y z}, rel x y → rel y z → rel x z

def catAnti (R : CatPre X) : Prop :=
  ∀ x y, R.rel x y → R.rel y x → x = y

def catSame (R : CatPre X) (x y : X) := R.rel x y ∧ R.rel y x

def catThin (R : CatPre X) : CatData X where
  Hom x y := PLift (R.rel x y)
  unit x := ⟨R.stay x⟩
  seq f g := ⟨R.pass f.down g.down⟩
  start _ := Subsingleton.elim _ _
  finish _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

/-!
**Lemma 45.1 · Mutual comparison.** In a preorder two objects are mutually comparable in both directions exactly when there exists an isomorphism between them in the associated thin category.

**Proof.** Lift the two comparisons to morphisms. The composite in either order agrees with the appropriate identity because parallel morphisms are unique. Conversely the forward and reverse fields of an isomorphism immediately supply the comparisons.
-/

theorem catThinIso (R : CatPre X) (x y : X) :
    catSame R x y ↔ Nonempty (CatIsom (catThin R) x y) := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨⟨h⟩, ⟨k⟩, rfl, rfl⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.fwd.down, e.rev.down⟩

/-!
**Theorem 45.2 · Univalence for a thin category.** The category associated with a preorder passes the native comparison test exactly when the preorder is antisymmetric.

**Proof.** If the test passes, isomorphic objects are equal. Convert a pair of comparisons to an isomorphism by the preceding lemma. Conversely antisymmetry gives the skeletal condition by applying it to the two arrows of any isomorphism. Parallel isomorphisms have equal forward arrows by thinness, so Lemma 43.1 identifies them. Apply Exercise 43.4.
-/

theorem catAntiTest (R : CatPre X) : catNative (catThin R) ↔ catAnti R := by
  constructor
  · intro h x y p q
    obtain ⟨e⟩ := (catThinIso R x y).mp ⟨p,q⟩
    exact catNativeSkeletal h x y e
  · intro h
    apply catNativeBuild
    · exact fun x y e => h x y e.fwd.down e.rev.down
    · intro x y p q
      apply catIsomExt
      exact @Subsingleton.elim (PLift (R.rel x y)) _ p.fwd q.fwd

/-!
**Exercise 45.3 · The equivalence relation to remove.** Check directly that mutual comparison is reflexive, symmetric and transitive.

**Solution.** Reflexivity supplies both directions at a single object. Exchanging two comparisons proves symmetry. For transitivity compose the forward comparisons in order and the reverse comparisons in reverse order. These are exactly the operations behind the identity, inverse and composite of thin isomorphisms.
-/

theorem catMutualLaws (R : CatPre X) :
    (∀ x, catSame R x x) ∧ (∀ x y, catSame R x y → catSame R y x) ∧
    ∀ x y z, catSame R x y → catSame R y z → catSame R x z := by
  exact ⟨fun x => ⟨R.stay x, R.stay x⟩, fun _ _ h => h.symm,
    fun _ _ _ h k => ⟨R.pass h.1 k.1, R.pass k.2 h.2⟩⟩

/-!
## A catalogue with two names at every rank

Take pairs consisting of a natural number and a Boolean tag. An object lies below another precisely when its number is at most the number of the other. Imagine two naming conventions for each stage in a cumulative hierarchy. The tag matters to the syntax, but the rule for comparison never inspects it. In Lean the symbol for the order of natural numbers refers to the usual inductively generated order, with its reflexivity and transitivity laws.
-/

def catRanks : CatPre (Nat × Bool) where
  rel x y := x.1 ≤ y.1
  stay x := Nat.le_refl x.1
  pass h k := Nat.le_trans h k

/-!
**Example 45.4 · Exactly which names agree?** Two tagged ranks are mutually comparable in both directions if and only if their numbers agree.

**Proof.** Two inequalities of numbers in opposite directions give equality by antisymmetry of the natural number order. Conversely equality supplies both inequalities by reflexivity after substitution. The tags do not occur in the argument.
-/

theorem catRankSame (x y : Nat × Bool) :
    catSame catRanks x y ↔ x.1 = y.1 := by
  constructor
  · exact fun h => Nat.le_antisymm h.1 h.2
  · intro h
    exact ⟨Nat.le_of_eq h, Nat.le_of_eq h.symm⟩

/-!
**Exercise 45.5 · Failure at the least rank.** Show that the associated category fails the native comparison test by using only the objects of rank zero.

**Solution.** The objects with number zero and opposite tags are mutually comparable. Passing the test would force them equal by Theorem 45.2. Applying the second projection yields equality of the distinct Boolean constructors.
-/

theorem catRankFailure : ¬ catNative (catThin catRanks) := by
  intro h
  have k := (catAntiTest _).mp h (0,false) (0,true)
    (Nat.le_refl _) (Nat.le_refl _)
  have w : false = true := congrArg Prod.snd k
  cases w

/-!
## The admissible observations

A monotone map between preorders takes related pairs to related pairs in the same order. Such a map supplies a functor between their thin categories. On each arrow it uses the supplied implication, and all functor equations hold by uniqueness of parallel arrows. An observation into a partial order must return equal answers on mutually comparable objects.
-/

def catMono (R : CatPre X) (S : CatPre Y) (f : X → Y) : Prop :=
  ∀ {x y}, R.rel x y → S.rel (f x) (f y)

/-!
**Proposition 45.6 · Invariance of observations.** If S is antisymmetric and f is monotone from R to S, then f takes equal values on mutually comparable inputs.

**Proof.** Apply monotonicity to both comparisons. The resulting inequalities of outputs run in opposite directions. Antisymmetry of S identifies the outputs.
-/

theorem catObserve (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (h : catMono R S f) (k : catSame R a b) :
    f a = f b := by
  exact s _ _ (h k.1) (h k.2)

/-!
**Exercise 45.7 · A test for a proposed report.** A report sends each tagged rank to its Boolean tag alone. Could it be monotone for some partial order on Bool?

**Solution.** In any such target order Proposition 45.6 forces the reported tags of the two objects of rank zero to agree. This is impossible. The obstruction concerns antisymmetry of the target itself and is independent of how the two tags are ordered.
-/

theorem catBadReport (S : CatPre Bool) (s : catAnti S) :
    ¬ catMono catRanks S Prod.snd := by
  intro h
  have e : false = true := catObserve catRanks S s Prod.snd h
    ((catRankSame (0,false) (0,true)).mpr rfl)
  cases e

/-!
# 46. A Rezk completion by principal lower sets

We want to replace the tagged hierarchy by an order in which exact agreement on all order questions determines an object. Merely discarding the Boolean tag works there, but a general preorder may come with no preferred coordinate to keep. Yoneda suggests a choice of coordinates supplied by the order itself.

## The observable profile

For x in a preorder R define its principal lower set to consist of all z below x. Think of z as a test object. The lower set records the answer to every question of the form asking whether z maps to x. We use predicates as sets and implication at each point as inclusion. A predicate is a lower set when it contains everything below each of its elements.
-/

def catProfile (R : CatPre X) (x z : X) : Prop := R.rel z x

def catIncl (P Q : X → Prop) : Prop := ∀ z, P z → Q z

def catLower (R : CatPre X) (P : X → Prop) : Prop :=
  ∀ x y, R.rel x y → P y → P x

/-!
**Lemma 46.1 · Closure under smaller tests.** Every principal lower set really is lower.

**Proof.** If the second test is below the object and the first test is below the second, transitivity places the first below the object. This implication is restriction of a probe along an arrow, in the language of Chapter 44.
-/

theorem catClosed (R : CatPre X) (x : X) :
    catLower R (catProfile R x) := by
  exact fun _ _ h k => R.pass h k

/-!
**Theorem 46.2 · Yoneda for lower sets.** If P is lower, inclusion of the principal lower set of x in P is equivalent to membership of x in P.

**Proof.** The test x belongs to its own profile by reflexivity. Feed it to the inclusion to get membership in P. Conversely if x belongs to P, every test below x belongs as well by the lower set condition. The test x used in the first direction plays the role of the identity probe.
-/

theorem catLowerYoneda (R : CatPre X) (P : X → Prop)
    (h : catLower R P) (x : X) :
    catIncl (catProfile R x) P ↔ P x := by
  constructor
  · exact fun k => k x (R.stay x)
  · exact fun k z w => h z x w k

/-!
**Exercise 46.3 · Preserve and reflect order.** Show that inclusion of the profile of x in the profile of y is equivalent to x being below y.

**Solution.** Use the preceding theorem with P the profile of y, a lower set by Lemma 46.1. Membership of x then means just that x is below y. This is full faithfulness for the thin Yoneda embedding.
-/

theorem catProfileOrder (R : CatPre X) (x y : X) :
    catIncl (catProfile R x) (catProfile R y) ↔ R.rel x y := by
  exact catLowerYoneda R _ (catClosed R y) x

/-!
**Proposition 46.4 · Equal profiles.** Two objects have equal profiles if and only if they are mutually comparable in both directions.

**Proof.** Equal predicates include each other, so use Exercise 46.3 twice. Conversely mutual comparison gives both inclusions. At every test the two propositions are therefore logically equivalent. Proposition and function extensionality identify the predicates by Theorem 4.1.
-/

theorem catProfileEqual (R : CatPre X) (x y : X) :
    catProfile R x = catProfile R y ↔ catSame R x y := by
  constructor
  · intro h
    constructor
    · apply (catProfileOrder R x y).mp
      rw [h]
      exact fun _ k => k
    · apply (catProfileOrder R y x).mp
      rw [h]
      exact fun _ k => k
  · rintro ⟨h,k⟩
    apply (predicateIdentity _ _).mpr
    exact fun z => ⟨(catProfileOrder R x y).mpr h z,
      (catProfileOrder R y x).mpr k z⟩

/-!
## Keep only what is represented

The collection of all lower sets is generally too large for the present purpose. We would acquire objects with no representative in the original category. Instead retain exactly the predicates that occur as profiles. Existence of a representative is recorded as a proposition, so the representative is absent from the data of an object. This detail is decisive. If we stored a chosen representing object as an additional coordinate, the two tagged names could reappear in the completed order.

Equip the resulting type with inclusion. Call the map sending x to its profile the unit of completion. The certificate on that profile uses x as a witness. The next proof will use only the predicate when comparing objects.
-/

def CatCompletion (R : CatPre X) :=
  {P : X → Prop // ∃ x, catProfile R x = P}

def catEta (R : CatPre X) (x : X) : CatCompletion R :=
  ⟨catProfile R x, x, rfl⟩

def catCompleted (R : CatPre X) : CatPre (CatCompletion R) where
  rel P Q := catIncl P.val Q.val
  stay _ _ h := h
  pass h k z p := k z (h z p)

/-!
**Theorem 46.5 · Univalence of the completion.** The completed preorder is antisymmetric, so its associated category passes the native comparison test.

**Proof.** Two inclusions give logical equivalence on each test, hence equality of the underlying predicates as before. The two certificates that these are principal lower sets then agree by proof irrelevance. Use Theorem 45.2 to pass from antisymmetry to the native test.
-/

theorem catCompleteAnti (R : CatPre X) :
    catAnti (catCompleted R) ∧ catNative (catThin (catCompleted R)) := by
  have h : catAnti (catCompleted R) := by
    intro P Q p q
    apply Subtype.ext
    exact (predicateIdentity _ _).mpr (fun z => ⟨p z, q z⟩)
  exact ⟨h, (catAntiTest _).mpr h⟩

/-!
**Exercise 46.6 · A weak equivalence.** Prove that the unit both preserves and reflects the order, and that every element in the completion is equal to an image.

**Solution.** The first assertion is the profile inclusion calculation. For the second, take the representative supplied in the existential certificate of the target profile. Its profile agrees with that of the target, hence their subtype elements agree. This use of an existential witness is within a proof of another proposition. It does not construct a section of the unit.
-/

theorem catWeak (R : CatPre X) :
    (∀ x y, (catCompleted R).rel (catEta R x) (catEta R y) ↔ R.rel x y) ∧
    ∀ P : CatCompletion R, ∃ x, catEta R x = P := by
  refine ⟨catProfileOrder R, ?_⟩
  intro P
  obtain ⟨x,h⟩ := P.property
  exact ⟨x, Subtype.ext h⟩

/-!
A functor is essentially surjective when each object in its target is merely isomorphic to some image object. Here and below the word merely means that the existence is asserted without including a chosen witness as part of the functor. A fully faithful and essentially surjective functor is called a weak equivalence. Our order calculation gives exactly this property for the unit. In the target partial order, isomorphic objects are equal, which explains the equality in Exercise 46.6.

**Counterexample 46.7 · Why the image restriction matters.** The empty predicate is lower in every preorder but cannot equal any principal lower set.

**Proof.** The lower set implication has an impossible premise. If some principal lower set were empty, its generating object would belong to the empty predicate by reflexivity. This gives a contradiction even when no prior assumption that the domain is inhabited was made. The putative generator would itself supply an inhabitant.
-/

theorem catExtraObject (R : CatPre X) :
    catLower R (fun _ => False) ∧ ¬ ∃ x, catProfile R x = fun _ => False := by
  constructor
  · exact fun _ _ _ h => h
  · rintro ⟨x,h⟩
    have k : catProfile R x x := R.stay x
    rw [h] at k
    exact k

/-!
## Returning to ranks

Each principal lower set in the tagged example contains both names of every rank up through its last rank. The last rank can be read from any generator. We can demonstrate the exact identification of names without first constructing a function selecting that number.

**Exercise 46.8 · The two names coalesce.** Show that the images of two tagged ranks under the unit agree exactly when the ranks agree numerically.

**Solution.** Equality in the completion implies equality of the underlying profiles. Conversely subtype extensionality turns profile equality into equality there. Apply Proposition 46.4 and the explicit computation of mutual comparison in Example 45.4.
-/

theorem catRankImage (x y : Nat × Bool) :
    catEta catRanks x = catEta catRanks y ↔ x.1 = y.1 := by
  rw [← catRankSame, ← catProfileEqual]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-!
# 47. The universal property of completion

The profile construction solved a problem about objects. We now ask a question about maps. Given a monotone observation from the original preorder into a partial order, does it come from an observation on the completion? If it does, could the extension be ambiguous? Finally, how do we compare two such extensions without inspecting all the new profiles?

## Descending a map

The tempting formula is to evaluate the observation at the generator of a given profile. But a profile generally has many generators. We must prove that the output value is determined even if the input generator is not. Proposition 45.6 explains why antisymmetry of the target is the right condition.

**Lemma 47.1 · Independence of the generator.** Suppose S is antisymmetric and f is monotone from R to S. For any P in the completion of R there exists a value y in S such that f takes the value y at every generator of P.

**Proof.** Choose a representative x in the proof of the existence statement and take its value. Any other generator z has the same profile as x. By Proposition 46.4 the two are mutually comparable. Invariance of monotone observations identifies their values.
-/

theorem catWellDefined (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (hf : catMono R S f) (P : CatCompletion R) :
    ∃ y, ∀ z, catEta R z = P → f z = y := by
  obtain ⟨x,h⟩ := (catWeak R).2 P
  refine ⟨f x, ?_⟩
  intro z k
  apply catObserve R S s f hf
  apply (catProfileEqual R z x).mp
  exact congrArg Subtype.val (k.trans h.symm)

/-!
**Exercise 47.2 · Uniqueness before existence.** Suppose g and h are arbitrary functions on the completion into the same type. Show that agreement on all unit images implies equality. Which properties of the target matter here?

**Solution.** By function extensionality fix a profile P. In this equality proof write P as the image of some x using Exercise 46.6. The hypothesis at x settles the equation. No relation on the target was needed. In particular this argument applies to any two proposed extensions of the same observation.
-/

theorem catOnImages (R : CatPre X) (g h : CatCompletion R → Y)
    (k : ∀ x, g (catEta R x) = h (catEta R x)) : g = h := by
  funext P
  obtain ⟨x,rfl⟩ := (catWeak R).2 P
  exact k x

/-!
## Comparing observations

Order observations pointwise. One is below another when at every input the first output is below the second. For functors into a thin category this is exactly existence of a natural transformation. Its component at each object must be a comparison there. Naturality holds because both routes in its square are parallel morphisms in the thin category.

**Proposition 47.3 · Test the order on generators.** A pointwise inequality of functions on the completion holds if and only if it holds on unit images.

**Proof.** Restriction gives the forward direction. Conversely, for each profile use surjectivity of the unit to replace it with an image and apply the corresponding comparison. The target may be any preorder and the functions need not be monotone.
-/

theorem catOrderOnImages (R : CatPre X) (S : CatPre Y)
    (g h : CatCompletion R → Y) :
    (∀ P, S.rel (g P) (h P)) ↔
    ∀ x, S.rel (g (catEta R x)) (h (catEta R x)) := by
  constructor
  · exact fun k x => k (catEta R x)
  · intro k P
    obtain ⟨x,rfl⟩ := (catWeak R).2 P
    exact k x

/-!
**Exercise 47.4 · Test monotonicity on generators.** Prove that a function g from the completed order to S is monotone exactly when its restriction along the unit is monotone.

**Solution.** In the forward direction use preservation of the order by the unit and then monotonicity of g. Conversely express the two profiles as images. Their comparison implies comparison of their generators by reflection of order. Now the hypothesis on the restriction applies.
-/

theorem catCheckMono (R : CatPre X) (S : CatPre Y)
    (g : CatCompletion R → Y) :
    catMono (catCompleted R) S g ↔ catMono R S (fun x => g (catEta R x)) := by
  constructor
  · intro h x y k
    exact h (((catWeak R).1 x y).mpr k)
  · intro h P Q k
    obtain ⟨x,rfl⟩ := (catWeak R).2 P
    obtain ⟨y,rfl⟩ := (catWeak R).2 Q
    exact h (((catWeak R).1 x y).mp k)

/-!
## Selecting unique values

Lemma 47.1 is an assertion in Prop. A Lean function that returns a value in Y cannot in general be defined by eliminating such a proof directly into a data type. We use classical choice below and hence mark this definition noncomputable. The specification identifies the selected value uniquely, by evaluating it at any generator. In a setting with propositional truncation one can instead eliminate a mere witness into the proposition that consists of an output equipped with its uniqueness condition. We will return to this method in Chapter 48.
-/

noncomputable def catDescend (R : CatPre X) (S : CatPre Y)
    (s : catAnti S) (f : X → Y) (hf : catMono R S f) (P : CatCompletion R) :
    Y := Classical.choose (catWellDefined R S s f hf P)

/-!
**Lemma 47.5 · Agreement on the unit.** The selected function agrees with the original observation on each generator.

**Proof.** Specialize the specification of the selected value at the profile of x. Supply x as generator with its reflexive certificate. Reverse the equality to place the extension on the left.
-/

theorem catDescendBeta (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (hf : catMono R S f) (x : X) :
    catDescend R S s f hf (catEta R x) = f x := by
  exact (Classical.choose_spec (catWellDefined R S s f hf _) x rfl).symm

/-!
**Theorem 47.6 · Extension.** Every monotone map from R into a partial order S has a monotone extension along the unit. It is the unique function agreeing on the unit.

**Proof.** Use the selected function. The lemma proves agreement, so its restriction is monotone. Exercise 47.4 gives monotonicity of the function itself. Any other proposed function agreeing there coincides on all unit images and therefore everywhere by Exercise 47.2.
-/

theorem catExtension (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (hf : catMono R S f) :
    ∃ g : CatCompletion R → Y, catMono (catCompleted R) S g ∧
      (∀ x, g (catEta R x) = f x) ∧
      ∀ h, (∀ x, h (catEta R x) = f x) → h = g := by
  have e := catDescendBeta R S s f hf
  refine ⟨catDescend R S s f hf, ?_, e, ?_⟩
  · apply (catCheckMono R S _).mpr
    intro x y k
    change S.rel (catDescend R S s f hf (catEta R x))
      (catDescend R S s f hf (catEta R y))
    rw [e, e]
    exact hf k
  · intro h w
    exact catOnImages R _ _ (fun x => (w x).trans (e x).symm)

/-!
## An isomorphism of map sets

A universal property should identify the comparison map itself. Here that map is restriction, given by composing with the unit. We package the monotone maps as a subtype, so that two observations with equal underlying functions agree. Proposition 47.3 also shows that the isomorphism respects and reflects the pointwise order.
-/

def CatMaps (R : CatPre X) (S : CatPre Y) := {f : X → Y // catMono R S f}

def catRestrict (R : CatPre X) (S : CatPre Y)
    (g : CatMaps (catCompleted R) S) : CatMaps R S :=
  ⟨fun x => g.val (catEta R x), (catCheckMono R S g.val).mp g.property⟩

/-!
**Theorem 47.7 · The thin universal property.** Restriction along the unit is an isomorphism from the set of monotone maps on the completion to the set of monotone maps on the original preorder, for any partially ordered target.

**Proof.** For each map on the original preorder use Theorem 47.6 to choose its extension with a monotonicity certificate. Restricting this extension gives the original map by agreement on generators. In the other order, extending a restriction gives the original function on unit images, hence everywhere. Subtype extensionality completes both inverse laws.
-/

theorem catUniversal (R : CatPre X) (S : CatPre Y) (s : catAnti S) :
    ∃ e : Iso (CatMaps (catCompleted R) S) (CatMaps R S),
      e.go = catRestrict R S := by
  have h (f : CatMaps R S) := catExtension R S s f.val f.property
  let g (f : CatMaps R S) : CatMaps (catCompleted R) S :=
    ⟨Classical.choose (h f), (Classical.choose_spec (h f)).1⟩
  have k (f : CatMaps R S) (x : X) : (g f).val (catEta R x) = f.val x :=
    (Classical.choose_spec (h f)).2.1 x
  refine ⟨⟨catRestrict R S, g, ?_, ?_⟩, rfl⟩
  · intro t
    exact Subtype.ext (catOnImages R _ _ (k (catRestrict R S t)))
  · intro f
    exact Subtype.ext (funext (k f))

/-!
**Exercise 47.8 · The target condition matters.** Show that even as a function the identity on tagged ranks has no extension along the unit to the completed order with values in the original tagged ranks.

**Solution.** The two names for rank zero have equal images by Exercise 46.8. A function evaluated there must give the same output. Agreement with the identity would give two different tags. Thus a monotone function to a preorder that fails antisymmetry can lack an extension with literal equality on objects.
-/

theorem catNoRetraction :
    ¬ ∃ g : CatCompletion catRanks → Nat × Bool,
      ∀ x, g (catEta catRanks x) = x := by
  rintro ⟨g,h⟩
  have e := (catRankImage (0,false) (0,true)).mpr rfl
  have k := congrArg g e
  rw [h,h] at k
  have w : false = true := congrArg Prod.snd k
  cases w

/-!
# 48. The replete image and the general theorem

Can we use the same construction for a category that has several morphisms between two objects? Some of the thin argument survives word for word. Some of it would lose the very information we set out to preserve. We first isolate the general argument in intensional type theory and then test its consequences in the formal calculation of orders.

## The size and path assumptions

In this section work in intensional type theory with function extensionality, univalent universes of sufficient size and propositional truncation. We consider precategories with small hom sets. The objects of the starting precategory A also form a small type. Presheaves have values in small sets. Their collection may be large. All categories of functors below are formed at levels large enough to contain the data in question. No resizing of the completed object type into the original universe is claimed.

The following argument develops the Rezk completion of Ahrens, Kapulkin and Shulman, Univalent categories and the Rezk completion, Sections 6 through 8. Its object paths are intensional. The Lean statements in this chapter concern the thin case of the preceding chapters.

A functor between precategories maps objects and morphisms and preserves identities and composition. A natural transformation gives a morphism between the two values at each object. For every arrow, following the first functor then the target component must agree with following the source component then the second functor. A natural isomorphism is a natural transformation with invertible components. Indeed, the naturality equations can be multiplied on either side by component inverses to give the naturality of the inverse components. The unit laws then give the two inverse laws pointwise.

## Why the presheaf category is univalent

For functors into a univalent category D, a natural isomorphism first gives an objectwise family of paths by univalence of D. Function extensionality turns these paths into a path between the object assignments. To lift it to a path of functors we must show equality of the arrow assignments after transport. By induction on endpoint paths, transporting an arrow means first applying the inverse comparison at its source and finally the forward comparison at its target. The one-sided calculation appeared in Exercise 43.6. For both endpoints reflexive the assertion reduces to the two unit laws, proving the formula by path induction with both endpoints variable.

Thus the transported arrow agrees with the second functor exactly when the naturality square commutes. These equations are propositions since the hom types are sets. The functor laws are propositions too. In the identity type of the record of a functor, the first coordinate is the path of object assignments and the second amounts to these very equations. Replacing the first coordinate by the equivalent family of component isomorphisms and the second by the naturality squares gives a natural isomorphism. The construction sends reflexivity to the identity natural isomorphism, so path induction identifies it with the canonical comparison. This proves univalence of the functor category.

Apply this to functors out of the opposite category of A, whose arrows are those of A reversed, into the category of small sets. The latter is univalent by universe univalence, since being a set is a proposition and an isomorphism of sets amounts to an equivalence. We obtain a univalent category of presheaves. The proof of Chapter 44 works there with function extensionality and proposition-valued naturality laws.

## Constructing the image

Take the full subcategory B of those presheaves that are merely isomorphic to a representable. Full means that all the original morphisms between retained objects are retained. This is a replete image since composing a representing isomorphism with another isomorphism gives a representing isomorphism for the other endpoint. Merely having such a presentation suffices throughout this argument as the membership condition is a proposition. Thus paths of objects in the subcategory are the paths of their underlying presheaves. Fullness gives the same isomorphisms. Univalence of the presheaf category descends to B.

Yoneda now gives a functor H from A to B. It is fully faithful by the evaluation argument of Chapter 44. It is essentially surjective by the defining membership predicate. We have produced a weak equivalence into a univalent category. In the thin construction the membership predicate recorded mere equality to a profile. In the general construction the relevant equality of presheaves carries all the information of a natural isomorphism.

## Why a weak equivalence suffices

Let H be any fully faithful and essentially surjective functor from A to B and let D be univalent. Restriction along H takes functors on B with values in D to functors on A with values in D. We will justify that this is an equivalence. The issue is the absence of a simultaneous choice of presentations.

For b in B call a pair of an object a and an isomorphism i from H a to b a presentation. Between two presentations of b there is a unique comparison arrow in A whose image is i followed by the inverse of the second presenting isomorphism. This uses full faithfulness on the indicated pair of objects. The comparison is invertible by lifting the inverse and testing the two composites under H. The comparisons from a presentation to itself are identities and successive comparisons compose to the direct comparison. Both facts follow under H by cancellation and then by faithfulness.

Fix a functor F on A with values in D. A compatible value at b consists of an object d of D and, for every presentation, an isomorphism from F a to d. Compatibility means that following F of a comparison by the second isomorphism gives the first. Given one presentation, such data are contractible. As center take F of its presenting object, using the comparisons into the chosen presentation for the isomorphisms. Compatibility follows from the composition of comparisons.

For any other candidate, its component at the chosen presentation gives an isomorphism from the center object to the candidate object. Univalence of D converts it to a path. Transport along that path postcomposes the family of isomorphisms with this component, giving the other family by compatibility. Function extensionality and the proposition-valued compatibility laws finish the contraction. Contractibility itself is a proposition, so mere existence of a presentation suffices to obtain this contraction. Use its center for the extended value. This last step is exactly where replacing univalence with a claim about mere existence of object equalities would leave a gap.

For a morphism u from b to c, take any presentations of b and c temporarily. Between their presenting objects lift the composite of the first presenting isomorphism, u and the inverse of the second presenting isomorphism. To obtain a map between the two center values in D, go back along the first center component, apply F to that lift, then follow the second center component. Changing presentations does not change this answer. Indeed the two possible lifts fit in a commuting square with the comparison arrows, as is seen by applying H and cancelling. Applying F and using compatibility at both ends cancels the comparisons.

Consequently there is a unique arrow giving this answer for every pair of presentations. For clarity, the type of arrows with this property is a proposition. Two candidates agree by using mere presentations to prove equality in a hom set, and the agreement certificates are propositions. To inhabit this proposition we may temporarily take actual presentations, use the displayed recipe and its independence, then eliminate the truncations. With compatible choices of intermediate presentation, identities and composites are preserved by direct cancellation. These equations are propositions, so temporary presentations suffice here too. The center components at identity presentations now give a natural isomorphism from F to the restriction of our extension. Naturality follows by the arrow recipe with those very presentations.

Finally a transformation between two restrictions extends uniquely. At a presentation of b, apply the first functor to the inverse presenting isomorphism, follow the given component at a, then apply the second functor to the presenting isomorphism. Naturality at comparison arrows gives independence, and naturality at lifted arrows gives the desired squares. The same unique-arrow argument eliminates the mere choices. Conversely any extension must have this formula by naturality at presentations. Restriction is therefore fully faithful and essentially surjective. Between univalent categories this yields an equivalence. Indeed the type of presentations of each target object is contractible by the unique lifted comparisons and source univalence, exactly as in the center argument above. The centers provide inverse objects, and lifting arrows after conjugation by the center isomorphisms gives the inverse functor. The presentation isomorphisms and their unique lifts give the two natural isomorphisms to identities.

## A checked consequence for orders

In the thin case one can test a second application of completion without repeating the entire construction. A partial order already distinguishes all its objects. We show exactly how this affects the unit and the choice of an inverse.

**Lemma 48.1 · When the unit is injective.** The unit of completion is injective precisely when its domain preorder is antisymmetric.

**Proof.** If the unit is injective, mutual comparison gives equality of profiles by Proposition 46.4 and therefore equality of unit images. Injectivity gives equality of the original objects. Conversely equal images have equal profiles, hence mutually comparable generators. Antisymmetry finishes.
-/

theorem catUnitTest (R : CatPre X) :
    (∀ x y, catEta R x = catEta R y → x = y) ↔ catAnti R := by
  constructor
  · intro h x y p q
    exact h x y (Subtype.ext ((catProfileEqual R x y).mpr ⟨p,q⟩))
  · intro h x y k
    have e := (catProfileEqual R x y).mp (congrArg Subtype.val k)
    exact h x y e.1 e.2

/-!
**Exercise 48.2 · An inverse without a new selection.** Given antisymmetry, use the extension theorem on the identity to obtain a monotone map back to the original preorder which is inverse on both sides.

**Solution.** Extend the identity by Theorem 47.6. This gives a left inverse immediately. The other composite agrees with the identity on each unit image by that left inverse law. Exercise 47.2 proves equality everywhere.
-/

theorem catOrderInverse (R : CatPre X) (h : catAnti R) :
    ∃ g : CatCompletion R → X, catMono (catCompleted R) R g ∧
      (∀ x, g (catEta R x) = x) ∧ ∀ P, catEta R (g P) = P := by
  obtain ⟨g,k,w,_⟩ := catExtension R R h id (fun t => t)
  refine ⟨g,k,w,?_⟩
  have e : (fun P => catEta R (g P)) = id := by
    apply catOnImages R
    intro x
    exact congrArg (catEta R) (w x)
  exact congrFun e

/-!
**Corollary 48.3 · Idempotence.** The unit from the completed order to its own completion is an isomorphism of sets with monotone inverse.

**Proof.** The first completion is antisymmetric by Theorem 46.5. Apply the preceding exercise and package its two inverse laws with the two functions. The inverse is monotone by construction, and the forward function preserves order by Exercise 46.6.
-/

theorem catTwice (R : CatPre X) :
    ∃ e : Iso (CatCompletion R) (CatCompletion (catCompleted R)),
      e.go = catEta (catCompleted R) ∧
      catMono (catCompleted (catCompleted R)) (catCompleted R) e.back := by
  obtain ⟨g,k,h,w⟩ := catOrderInverse _ (catCompleteAnti R).1
  exact ⟨⟨_,g,h,w⟩, rfl, k⟩

/-!
**Exercise 48.4 · Extend a comparison of catalogues.** Given a monotone map between two preorders, construct a monotone map on their completions that takes each generated profile to the profile generated by its image.

**Solution.** Compose the map with the unit in the target. The result is monotone since the unit preserves order. The target completion is antisymmetric, so the extension theorem applies to this composite. Agreement on the source unit is exactly the requested equation.
-/

theorem catMapComplete (R : CatPre X) (S : CatPre Y)
    (f : X → Y) (hf : catMono R S f) :
    ∃ g, catMono (catCompleted R) (catCompleted S) g ∧
      ∀ x, g (catEta R x) = catEta S (f x) := by
  have h : catMono R (catCompleted S) (fun x => catEta S (f x)) := by
    intro x y k
    exact ((catWeak S).1 _ _).mpr (hf k)
  obtain ⟨g,k,w,_⟩ := catExtension R _ (catCompleteAnti S).1 _ h
  exact ⟨g,k,w⟩

/-!
**Exercise 48.5 · Composition without inspecting a profile.** Suppose maps of completions extend f, g and their composite in the sense of the preceding exercise. Prove that the composite of the first two extensions is the third.

**Solution.** Test the proposed equality on a profile generated by x. The two extensions in sequence generate the profile of g applied to f of x, which is also the evaluation of the third extension. Equality on generators suffices, without selecting a generator for every profile simultaneously.
-/

theorem catComposeComplete (R : CatPre X) (S : CatPre Y) (T : CatPre Z)
    (f : X → Y) (g : Y → Z)
    (p : CatCompletion R → CatCompletion S)
    (q : CatCompletion S → CatCompletion T)
    (r : CatCompletion R → CatCompletion T)
    (hp : ∀ x, p (catEta R x) = catEta S (f x))
    (hq : ∀ y, q (catEta S y) = catEta T (g y))
    (hr : ∀ x, r (catEta R x) = catEta T (g (f x))) :
    q ∘ p = r := by
  apply catOnImages R
  intro x
  exact (congrArg q (hp x)).trans ((hq (f x)).trans (hr x).symm)

/-!
# 49. A space of possible origins

A surveyor can subtract the coordinates of two marks to obtain a displacement. Adding two displacements gives another displacement. Adding two marks has no such meaning until a convention selects a zero. The dial in Chapter 36 had the same feature. One could rotate from one state to another, but declaring a state to be zero supplied extra information. The word torsor formalizes this separation between points and displacements.

Our goal over the next six chapters is to calculate the possible families of such spaces, including their isomorphisms. Imagine a separate dial in every room. Each corridor specifies how to transfer a marking between the dials at its ends. A simultaneous choice of zero compatible with all corridors might be impossible, even when every transfer respects rotations. We want a test for this obstruction and a way of recognizing when two systems describe the same family.

## Multiplication conventions

A group consists of a set with an associative multiplication, a two-sided identity and inverses on both sides. We obtain our group by fixing an object o in a groupoid H and taking its loops. Every group can be presented this way using a one-object groupoid. We write ab for the product given by the composite H.seq a b, in the traversal convention of Chapter 20. The symbol 1 denotes the stationary loop. These group elements describe displacements, independently of the paths between rooms that will appear later.

A left action on a set X assigns a point a acting on x, written a · x, to a displacement a and point x. The identity acts trivially, and applying b followed by a gives the action of ab. The word left matters. In an action on the left, the factor nearest x acts first. In particular the regular left action of the group on itself is multiplication on the left.

A left torsor is a nonempty set with a left action such that for each x and y there is a unique a with a · x equal to y. Existence is transitivity, and uniqueness is freeness. We store the unique a as the difference from x to y. The first difference law says this answer works. The second says that asking for the displacement of a point obtained by a given action recovers the actor. We record mere nonemptiness, with no designated origin.
-/

variable {TB : Type u} {TH : GrpBase.{u,u} TB} {to₀ : TB}

structure torTorsor {B : Type u} (H : GrpBase.{u,u} B) (o : B)
    (X : Type u) where
  inhabited : Nonempty X
  act : H.Hom o o → X → X
  unit : ∀ x, act (H.unit o) x = x
  mul : ∀ a b x, act (H.seq a b) x = act a (act b x)
  diff : X → X → H.Hom o o
  hit : ∀ x y, act (diff x y) x = y
  read : ∀ x a, diff x (act a x) = a

/-!
**Theorem 49.1 · Coordinates at a point.** Fix x in a torsor X. The function taking a displacement a to a · x is an isomorphism of the underlying sets of displacements and points. Its inverse takes the difference from x.

**Proof.** After acting on x, take the difference from x. The second difference law returns a. Starting with a point y, the result of acting on x by the difference from x to y is y by the first law. This proves both inverse equations with the stated functions.
-/

theorem torCoordinates (t : torTorsor TH to₀ U) (x : U) :
    ∃ e : Iso (TH.Hom to₀ to₀) U, e.go = (fun a => t.act a x)
      ∧ e.back = t.diff x := by
  exact ⟨⟨fun a => t.act a x, t.diff x, t.read x, t.hit x⟩, rfl, rfl⟩

/-!
**Lemma 49.2 · Freeness.** If two displacements have equal effects at one point, then they are equal.

**Proof.** Apply the difference from that point to the proposed equality. Each side reduces by the second difference law. Agreement of the actions at every point would be more than is needed.
-/

theorem torFree (t : torTorsor TH to₀ U) (x : U)
    (a b : TH.Hom to₀ to₀) (h : t.act a x = t.act b x) : a = b := by
  exact (t.read x a).symm.trans ((congrArg (t.diff x) h).trans (t.read x b))

/-!
**Exercise 49.3 · The stationary displacement.** Show that a displacement fixing even one point equals the unit. Deduce the value of the difference from any point to itself.

**Solution.** Compare its effect at the fixed point with that of the unit and use freeness. The difference from x to x has exactly the fixed point property by the first difference law, so the same argument applies.
-/

theorem torStationary (t : torTorsor TH to₀ U) (x : U) :
    (∀ a, t.act a x = x → a = TH.unit to₀) ∧
      t.diff x x = TH.unit to₀ := by
  have f (a : TH.Hom to₀ to₀) (h : t.act a x = x) :
      a = TH.unit to₀ := torFree t x _ _ (h.trans (t.unit x).symm)
  exact ⟨f, f _ (t.hit x x)⟩

/-!
## The order of displacements

A common error is to copy the familiar expression for the displacement between two vectors without checking which side acts. The next calculation works without commutativity.

**Proposition 49.4 · The triangle of differences.** For points x, y and z, the difference from x to z is the product of the difference from y to z and the difference from x to y, in that order.

**Proof.** Apply each candidate to x. The direct difference gives z. In the product, the second factor takes x to y and the first takes y to z by the first difference law. The two actions agree at x, so use freeness.
-/

theorem torTriangle (t : torTorsor TH to₀ U) (x y z : U) :
    t.diff x z = TH.seq (t.diff y z) (t.diff x y) := by
  apply torFree t x
  rw [t.mul, t.hit, t.hit, t.hit]

/-!
**Exercise 49.5 · Reversal.** Express the difference from y back to x as an inverse.

**Solution.** In the triangle beginning and ending at y with intermediate point x, the product of the difference from x to y and the difference from y to x equals the stationary displacement at y. Apply Proposition 20.3 to this product.
-/

theorem torReversal (t : torTorsor TH to₀ U) (x y : U) :
    t.diff y x = TH.inv (t.diff x y) := by
  apply grpReverseUnique
  rw [← torTriangle, (torStationary t y).2]

/-!
The defining example of a torsor can now be given directly. The group operation itself is the action. The point to watch is that the inverse enters on the right in the difference formula.
-/

def torRegular (H : GrpBase.{u,u} TB) (o : TB) :
    torTorsor H o (H.Hom o o) where
  inhabited := ⟨H.unit o⟩
  act := H.seq
  unit := H.start
  mul := H.assoc
  diff x y := H.seq y (H.inv x)
  hit x y := by rw [H.assoc, H.backOut, H.finish]
  read x a := by rw [H.assoc, H.outBack, H.finish]

/-!
**Example 49.6 · The regular torsor.** Multiplication on the left makes the loop group a torsor. The difference from x to y is y times the inverse of x.

**Proof.** The unit supplies a point. The group unit and associativity laws give the action laws. Multiply y times the inverse of x by x on the right to recover y. Taking the difference from x to ax multiplies ax by the inverse of x on the right, returning a. Both calculations use associativity and one inverse law.
-/

theorem torRegularLaws (H : GrpBase.{u,u} TB) (o : TB) :
    ∃ t : torTorsor H o (H.Hom o o),
      (∀ a x, t.act a x = H.seq a x) ∧
      ∀ x y, t.diff x y = H.seq y (H.inv x) := by
  exact ⟨torRegular H o, fun _ _ => rfl, fun _ _ => rfl⟩

/-!
# 50. Equivariant maps and moving origins

Two surveyors use the same displacements in different spaces of marks. A translation between their systems should give the same result whether one first moves by a displacement and then translates, or first translates and then moves by that same displacement. This is equivariance. The group is held fixed. Allowing an automorphism of the displacement group in the comparison would change the problem.

A map between sets need not be invertible. Even a function commuting with all elements of a group action can collapse orbits. Equivariance between torsors for the same group is much more restrictive.

## Specify one value

The function torSend below takes a point x in the source to y in the target by measuring from x and reproducing the result from y. Its formula also has meaning at every other input z. An equivariant isomorphism is a carrier isomorphism with an equivariant forward map.
-/

def torEquiv (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (f : U → V) : Prop :=
  ∀ a x, f (s.act a x) = t.act a (f x)

def torArrow (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V) :=
  {e : Iso U V // torEquiv s t e.go}

def torSend (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (x : U) (y : V) (z : U) : V :=
  t.act (s.diff x z) y

/-!
**Lemma 50.1 · Measuring after a move.** The difference from x to the result of moving z by a is a times the difference from x to z.

**Proof.** Use the triangle through z. The last leg has difference a by the second difference law. Substitute this into Proposition 49.4.
-/

theorem torAfter (s : torTorsor TH to₀ U) (x z : U)
    (a : TH.Hom to₀ to₀) :
    s.diff x (s.act a z) = TH.seq a (s.diff x z) := by
  rw [torTriangle s x z (s.act a z), s.read]

/-!
**Proposition 50.2 · Reproducing a displacement.** The function torSend based at x and y is equivariant and takes x to y.

**Proof.** Measure from x after acting by a. Lemma 50.1 places a on the left of the old displacement. Acting by this product from y gives a acting on the old answer by the action law. The difference from x to itself is the identity by Exercise 49.3, so the image of x is y.
-/

theorem torBasedMap (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (x : U) (y : V) :
    torEquiv s t (torSend s t x y) ∧ torSend s t x y x = y := by
  constructor
  · intro a z
    unfold torSend
    rw [torAfter, t.mul]
  · unfold torSend
    rw [(torStationary s x).2, t.unit]

/-!
**Theorem 50.3 · One value determines an equivariant map.** For any equivariant f and any point x in the source, f equals the map torSend based at x and the image of x.

**Proof.** At z use the difference from x to z to obtain z by acting on x. Apply equivariance to bring this displacement outside f. The resulting point is the definition of torSend at z. Extensionality gives equality of functions.
-/

theorem torReconstruct (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (f : U → V) (hf : torEquiv s t f) (x : U) :
    f = torSend s t x (f x) := by
  funext z
  exact (congrArg f (s.hit x z)).symm.trans (hf _ x)

/-!
**Exercise 50.4 · Does translation preserve differences?** Show that measuring the difference of two translated points always returns their old displacement, provided the translation is equivariant.

**Solution.** Rewrite the translated endpoint using Theorem 50.3 at the starting point. The translated endpoint is then the result of acting by the original difference on the translated starting point. The second difference law in the target returns that original displacement.
-/

theorem torMeasure (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (f : U → V) (hf : torEquiv s t f) (x z : U) :
    t.diff (f x) (f z) = s.diff x z := by
  have h : f z = t.act (s.diff x z) (f x) :=
    congrFun (torReconstruct s t f hf x) z
  rw [h, t.read]

/-!
## Automatic invertibility

**Theorem 50.5 · Every equivariant map of torsors is invertible.** Given an equivariant f from s to t, there is a carrier isomorphism with forward map f and equivariant backward map.

**Proof.** In this existence proof take a point x of the nonempty source. Define the backward map by measuring from f x and reproducing from x. Proposition 50.2 gives its equivariance. Starting at z, translate and come back. The measured difference agrees with the original one by Exercise 50.4, so the return gives z. Starting at w in the target, translate back and then apply equivariance of f. Acting by the difference from f x to w recovers w.
-/

theorem torAutomatic (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (f : U → V) (hf : torEquiv s t f) :
    ∃ e : Iso U V, e.go = f ∧ torEquiv t s e.back := by
  obtain ⟨x⟩ := s.inhabited
  refine ⟨⟨f, torSend t s (f x) x, ?_, ?_⟩, rfl,
    (torBasedMap t s (f x) x).1⟩
  · intro z
    unfold torSend
    rw [torMeasure s t f hf, s.hit]
  · intro w
    unfold torSend
    rw [hf, t.hit]

/-!
Nonemptiness entered exactly when the proof selected x. If an empty action were allowed as a torsor, the unique map from the empty set to a regular torsor would satisfy equivariance vacuously and have no inverse. Conversely none of the formulas above needs a preferred point built into every torsor.

**Exercise 50.6 · Inverting a specified arrow.** Suppose e is already given as a carrier isomorphism and its encoder is equivariant. Prove equivariance of the decoder directly, without choosing an origin.

**Solution.** Encode both sides of the desired equation. On one side cancel the encoder against the decoder. On the other move the encoder past the action by equivariance and cancel again. Injectivity of the encoder gives the result.
-/

theorem torBackward (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (e : Iso U V) (h : torEquiv s t e.go) :
    torEquiv t s e.back := by
  intro a y
  apply (strCancel e _ _).mp
  rw [e.right, h, e.right]

/-!
## A change of coordinates

Fix a point x. Every point has coordinates relative to x. If the origin moves to b · x, the former coordinates a of a point must be replaced by a times the inverse of b. The coordinate of a symmetry requires a second correction, because the input point used to evaluate that symmetry has also moved.

**Theorem 50.7 · Conjugation under a change of origin.** Let f be an equivariant self-map. If the difference from x to f x is a, then the difference from b · x to its image under f is b times a times the inverse of b.

**Proof.** Compute the difference from x to the new image in two ways. Equivariance and Lemma 50.1 give ba. The triangle passing through the new origin gives the new difference times b. Cancel b on the right after multiplying ba by its inverse. This explains the order of all three factors.
-/

theorem torConjugate (s : torTorsor TH to₀ U) (f : U → U)
    (hf : torEquiv s s f) (x : U) (b : TH.Hom to₀ to₀) :
    s.diff (s.act b x) (f (s.act b x)) =
      TH.seq (TH.seq b (s.diff x (f x))) (TH.inv b) := by
  have h := torTriangle s x (s.act b x) (f (s.act b x))
  rw [hf, torAfter, s.read] at h
  apply grpCancelTail TH _ _ b
  rw [hf, TH.assoc _ (TH.inv b) b, TH.backOut, TH.finish]
  exact h.symm

/-!
# 51. The classifying groupoid

A group can be recovered as the symmetries of a suitably chosen object. There are many ways to do this. The groupoid of torsors has a special advantage. Its objects are all isomorphic and can still be kept separate when it matters that a construction depends on a choice of coordinates.

A groupoid is connected here if it is inhabited and any two objects admit an arrow. A pointed connected groupoid with a specified identification of its loop group with a group K is a groupoid presentation of a delooping of K. We will take K to be the loop group at o of H, and the distinguished object to be its regular left torsor. The notation BK is customary for this classifying space.

## Points, paths and the meaning of connectedness

Our objects are pairs consisting of a small carrier and its torsor structure. The arrows are the equivariant isomorphisms of Chapter 50. The groupoid thus lives one level above the carriers. An individual type of arrows has the same size as the carriers. We first give a convenient rule for comparing arrows.
-/

def torObject (H : GrpBase.{u,u} TB) (o : TB) :=
  Sigma (fun X : Type u => torTorsor H o X)

/-!
**Lemma 51.1 · Arrow extensionality.** If two torsor arrows have equal values at every point, the arrows are equal.

**Proof.** Lemma 29.2 gives equality of the underlying relabelings. Their equivariance fields are proofs of a proposition, so equality of the relabelings suffices by subtype extensionality.
-/

theorem torArrowExt {s : torTorsor TH to₀ U} {t : torTorsor TH to₀ V}
    (p q : torArrow s t) (h : ∀ x, p.val.go x = q.val.go x) :
    p = q := by
  exact Subtype.ext (strIsoExt _ _ h)

/-!
The identity function commutes with all displacements. Equivariance of a composite follows by moving the two functions past the displacement one at a time. The reverse arrow is valid by Exercise 50.6. The unit and associativity laws reduce to equality of the corresponding expressions on elements. For the inverse laws use the two cancellation equations of the isomorphism. These are all checked in the definition.
-/

def torBG (H : GrpBase.{u,u} TB) (o : TB) :
    GrpBase.{u,u+1} (torObject H o) where
  Hom s t := torArrow s.2 t.2
  unit _ := ⟨strId _, fun _ _ => rfl⟩
  seq p q := ⟨strThen p.val q.val, fun a x =>
    (congrArg q.val.go (p.property a x)).trans (q.property _ _)⟩
  inv p := ⟨strRev p.val, torBackward _ _ _ p.property⟩
  start _ := torArrowExt _ _ (fun _ => rfl)
  finish _ := torArrowExt _ _ (fun _ => rfl)
  assoc _ _ _ := torArrowExt _ _ (fun _ => rfl)
  outBack p := torArrowExt _ _ p.val.left
  backOut p := torArrowExt _ _ p.val.right

def torBase (H : GrpBase.{u,u} TB) (o : TB) : torObject H o :=
  ⟨H.Hom o o, torRegular H o⟩

/-!
**Proposition 51.2 · Connectedness.** The torsor groupoid contains the regular torsor and has an arrow between any two objects.

**Proof.** Use the regular torsor as the specified object. For a mere existence claim we may take one point in each of the two given torsors. The function reproducing displacements between these points is equivariant by Proposition 50.2. Theorem 50.5 promotes it to an isomorphism.
-/

theorem torConnected (H : GrpBase.{u,u} TB) (o : TB) :
    Nonempty (torObject H o) ∧
      ∀ s t, Nonempty ((torBG H o).Hom s t) := by
  refine ⟨⟨torBase H o⟩, ?_⟩
  intro s t
  obtain ⟨x⟩ := s.2.inhabited
  obtain ⟨y⟩ := t.2.inhabited
  have h := (torBasedMap s.2 t.2 x y).1
  obtain ⟨e, he, _⟩ := torAutomatic _ _ _ h
  exact ⟨⟨e, he.symm ▸ h⟩⟩

/-!
**Exercise 51.3 · Pointed torsors.** Fix an origin in each of two torsors. Show that there exists exactly one equivariant isomorphism taking the first origin to the second.

**Solution.** The map reproducing displacements gives the required value and equivariance. Use automatic invertibility to obtain the arrow. By Theorem 50.3 every candidate must have the same forward function, and Lemma 51.1 gives uniqueness of the entire arrow.
-/

theorem torChosenOrigin (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (x : U) (y : V) :
    ∃ p : torArrow s t, p.val.go x = y ∧
      ∀ q : torArrow s t, q.val.go x = y → q = p := by
  obtain ⟨h, hx⟩ := torBasedMap s t x y
  obtain ⟨e, he, _⟩ := torAutomatic _ _ _ h
  refine ⟨⟨e, he.symm ▸ h⟩, ?_, ?_⟩
  · change e.go x = y
    rw [he, hx]
  · intro q hq
    apply torArrowExt
    have eq := torReconstruct _ _ _ q.property x
    rw [hq, ← he] at eq
    exact congrFun eq

/-!
## Which multiplication?

The action of K on the regular torsor is by left multiplication. Which maps commute with that action? Right multiplications do, by associativity. Moreover they exhaust all the equivariant self-maps. Multiplication on the right has the additional benefit that successive maps in travel order give group multiplication in the written order.

**Lemma 51.4 · Right translation.** Every equivariant self-map of the regular torsor sends x to x times its value at the unit.

**Proof.** The element x is x acting on the unit. Equivariance moves x outside the map, leaving the map applied to the unit. The regular action gives the claimed product.
-/

theorem torTranslation (H : GrpBase.{u,u} TB) (o : TB)
    (f : H.Hom o o → H.Hom o o)
    (hf : torEquiv (torRegular H o) (torRegular H o) f) (x : H.Hom o o) :
    f x = H.seq x (f (H.unit o)) := by
  exact (congrArg f (H.finish x)).symm.trans (hf x _)

/-!
For each group element a the inverse of right multiplication by a is right multiplication by its inverse. Both cancellations follow after reassociating the last two factors. This gives a loop at the regular torsor.
-/

def torLoop (H : GrpBase.{u,u} TB) (o : TB) (a : H.Hom o o) :
    (torBG H o).Hom (torBase H o) (torBase H o) :=
  ⟨⟨fun x => H.seq x a, fun x => H.seq x (H.inv a),
     fun (x : H.Hom o o) => by rw [H.assoc, H.outBack, H.finish],
     fun (x : H.Hom o o) => by rw [H.assoc, H.backOut, H.finish]⟩,
    fun b x => H.assoc b x a⟩

/-!
**Theorem 51.5 · Recovering the loop group.** Sending a group element to right translation gives an isomorphism of sets from K to the loops at the regular torsor. It preserves multiplication in traversal order.

**Proof.** Evaluate a loop at the unit to obtain a candidate inverse. Evaluation of right translation returns its parameter by the unit law. In the other direction use Lemma 51.4 and arrow extensionality. To compare two successive translations with the translation for the product, evaluate at any x. The two expressions differ by associativity alone.
-/

theorem torDeloop (H : GrpBase.{u,u} TB) (o : TB) :
    ∃ e : Iso (H.Hom o o) ((torBG H o).Hom (torBase H o) (torBase H o)),
      e.go = torLoop H o ∧
      ∀ a b, e.go (H.seq a b) = (torBG H o).seq (e.go a) (e.go b) := by
  refine ⟨⟨torLoop H o, fun p => p.val.go (H.unit o), ?_, ?_⟩,
    rfl, ?_⟩
  · intro a
    exact H.start a
  · intro p
    exact torArrowExt _ _ (fun x => (torTranslation H o _ p.property x).symm)
  · intro a b
    exact torArrowExt _ _ (fun x => (H.assoc x a b).symm)

/-!
**Exercise 51.6 · The pointed loop.** Which of these translations preserve the specified origin of the regular torsor?

**Solution.** Evaluating translation by a at the unit gives a. Preservation of the origin is therefore exactly the equation that a be the unit. The pointed version has lost every other loop.
-/

theorem torPointedLoop (H : GrpBase.{u,u} TB) (o : TB)
    (a : H.Hom o o) :
    (torLoop H o a).val.go (H.unit o) = H.unit o ↔ a = H.unit o := by
  change H.seq (H.unit o) a = H.unit o ↔ _
  rw [H.start]

/-!
## From a groupoid to the univalent viewpoint

Here is the corresponding argument inside univalent mathematics, with sets as carriers. Encode the action by a function of two arguments and express its laws as propositions. Freeness and transitivity say that for each point the action at that point is an equivalence. In particular the difference function, if stored, is uniquely determined by the action. Mere inhabitation supplies the remaining property without selecting an origin. By the structure identity principle a path of such structures amounts to an equivariant equivalence. Indeed, transporting the function along an equivalence of carriers decodes the point argument, leaves the group argument fixed and encodes the result. Evaluating at encoded inputs gives precisely equivariance, as in Theorem 29.3.

The path spaces in that description are sets. Mere connectedness follows from mere inhabitation of the torsors by the construction in Proposition 51.2. Theorem 51.5 then computes the loops at the regular torsor. This explains the usual construction of BK as the type of K-torsors. The formal statements in this chapter compute the groupoid and its arrows directly. They do not convert the type of Lean records into a type with nontrivial native equalities.

For a further treatment of the classifying type and of presentations by generators, see [Delooping presented groups in homotopy type theory](https://arxiv.org/abs/2405.03264).
-/

/-!
# 52. Transport in a family of torsors

Return to the dials in different rooms. The displacement group K is the same everywhere. The rooms and their reversible routes form an indexing groupoid J. A principal K-bundle over this groupoid assigns a K-torsor to every object of J and an equivariant transport to every arrow. These transports must preserve stationary routes and composition. By Theorem 50.5 they are automatically invertible. In other words, we have a functor from J to the classifying groupoid of the last chapter.

We restrict the formal development to groupoids with small object and arrow types and torsors with small carriers. As before, the group K is represented by the loops of H at o. In the code, the type family X records the underlying sets of the torsors and P.fam is the transport of Chapter 21.

## Local coordinates

A choice of origins means just a point x at every object. No compatibility with transport is assumed. For an arrow p from i to j measure the displacement from the chosen origin at j to the transported origin from i. Denote the result by c of p. This one displacement determines the entire transport in these coordinates.
-/

variable {TI : Type u} {TJ : GrpBase.{u,u} TI}
variable {TX TY : TI → Type u} {ti tj tk : TI}

structure torBundle {I B : Type u} (J : GrpBase.{u,u} I)
    (H : GrpBase.{u,u} B) (o : B) (X : I → Type u) where
  part : ∀ i, torTorsor H o (X i)
  fam : GrpFamily J X
  respect : ∀ {i j} (p : J.Hom i j), torEquiv (part i) (part j) (fam.act p)

def torLabel (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i)
    (p : TJ.Hom ti tj) : TH.Hom to₀ to₀ :=
  (P.part tj).diff (x tj) (P.fam.act p (x ti))

/-!
**Figure 52 · Recording transport.** The vertical maps read coordinates relative to local origins. To move along the bottom edge, multiply on the right by the displacement c of p.

**Theorem 52.1 · A transfer in coordinates.** A point with coordinate a at i is taken along p to a point with coordinate a times c of p at j.

**Proof.** The point at i is obtained by acting with a on the local origin. By equivariance its image is obtained by acting with a on the transported origin. Write that transported origin as c of p acting on the origin at j, using the first difference law. The left action law combines the two displacements in the stated order.
-/

theorem torTransfer (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i)
    (p : TJ.Hom ti tj) (a : TH.Hom to₀ to₀) :
    P.fam.act p ((P.part ti).act a (x ti)) =
      (P.part tj).act (TH.seq a (torLabel P x p)) (x tj) := by
  unfold torLabel
  rw [P.respect p, (P.part tj).mul, (P.part tj).hit]

/-!
A label c for every arrow is a cocycle if the label on a stationary route is 1 and the label on a composite is the product of the labels in travel order. In the language of categories this is a functor to the one-object groupoid of K. The group is allowed to be noncommutative, so the multiplication order must appear in the definition.
-/

structure torCocycle {I B : Type u} (J : GrpBase.{u,u} I)
    (H : GrpBase.{u,u} B) (o : B) where
  val : {i j : I} → J.Hom i j → H.Hom o o
  unit : ∀ i, val (J.unit i) = H.unit o
  mul : ∀ {i j k} (p : J.Hom i j) (q : J.Hom j k),
    val (J.seq p q) = H.seq (val p) (val q)

/-!
**Proposition 52.2 · Transport produces a cocycle.** For a bundle P and any choice x of origins, the labels torLabel form a cocycle.

**Proof.** Transport along an identity fixes the local origin, so its displacement is the unit. To analyze p followed by q, apply the first transport to the origin. The result has coordinate c of p at the middle object. By Theorem 52.1 the new coordinate after q is the product of c of p with c of q. The composition law for transport and the second difference law identify this product with the composite label.
-/

theorem torCocycleLaw (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i) :
    ∃ c : torCocycle TJ TH to₀, ∀ {i j} (p : TJ.Hom i j),
      c.val p = torLabel P x p := by
  refine ⟨⟨fun p => torLabel P x p, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    unfold torLabel
    rw [P.fam.act_id, (torStationary _ _).2]
  · intro i j k p q
    have m := torTransfer P x q (torLabel P x p)
    unfold torLabel at m ⊢
    rw [(P.part j).hit] at m
    rw [P.fam.act_seq, m, (P.part k).read]

/-!
**Exercise 52.3 · The return ticket.** Show that the label of the reverse route is the inverse of the label of the route.

**Solution.** Multiply the label of the route by that of its reverse. By the cocycle law this gives the label on a stationary path, hence the unit. Proposition 20.3 identifies the second factor as the inverse of the first.
-/

theorem torReverseRoute (c : torCocycle TJ TH to₀) (p : TJ.Hom ti tj) :
    c.val (TJ.inv p) = TH.inv (c.val p) := by
  apply grpReverseUnique
  rw [← c.mul, TJ.outBack, c.unit]

/-!
## Building the bundle back

Place a regular torsor in every room. On an arrow p multiply the input on the right by the prescribed label. This commutes with the left action by associativity. The identity and composition laws are exactly the two cocycle conditions, with one application of associativity in the composite case. We call this the coordinate bundle.
-/

def torGlue (c : torCocycle TJ TH to₀) :
    torBundle TJ TH to₀ (fun _ => TH.Hom to₀ to₀) where
  part _ := torRegular TH to₀
  fam := {
    act := fun p a => TH.seq a (c.val p)
    act_id := fun a => by rw [c.unit, TH.finish]
    act_seq := fun p q a => by rw [c.mul, TH.assoc]
  }
  respect _ := fun a b => TH.assoc a b _

/-!
**Proposition 52.4 · Recovering the labels.** Reading the coordinate bundle at the unit origins returns the original cocycle on each arrow.

**Proof.** The transported unit is the unit multiplied by the label, which is the label. Taking the difference from the unit returns that same label. In the code we use the second difference law after writing the result as the label acting on the unit.
-/

theorem torReadBack (c : torCocycle TJ TH to₀) (p : TJ.Hom ti tj) :
    torLabel (torGlue c) (fun _ => TH.unit to₀) p = c.val p := by
  change (torRegular TH to₀).diff (TH.unit to₀)
    (TH.seq (TH.unit to₀) (c.val p)) = _
  rw [TH.start]
  exact (congrArg ((torRegular TH to₀).diff (TH.unit to₀))
    (TH.finish (c.val p)).symm).trans ((torRegular TH to₀).read _ _)

/-!
**Exercise 52.5 · Detecting coherent origins.** With origins x fixed in a bundle P, show that x is a coherent section exactly when every measured label is the unit.

**Solution.** If the origins agree under transport, every measurement compares a point with itself. Conversely a unit measurement means the transported origin is obtained by acting with the unit on the chosen target origin. The action law fixes this origin.
-/

theorem torZeroTest (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i) :
    grpCoherent P.fam x ↔
      ∀ {i j} (p : TJ.Hom i j), torLabel P x p = TH.unit to₀ := by
  constructor
  · intro h i j p
    unfold torLabel
    rw [h p, (torStationary _ _).2]
  · intro h i j p
    have k := (P.part j).hit (x j) (P.fam.act p (x i))
    have hp := h p
    unfold torLabel at hp
    rw [hp, (P.part j).unit] at k
    exact k.symm

/-!
**Theorem 52.6 · The origin correction.** In the coordinate bundle of c, a family of points r is coherent precisely when for each p from i to j, the label of p is the inverse of r at i times r at j.

**Proof.** Coherence says that r at i multiplied on the right by the label equals r at j. Multiply on the left by the inverse of r at i and cancel. Conversely substitute this expression for the label, associate the first two factors and cancel. This gives the original equation of coherence.
-/

theorem torCorrection (c : torCocycle TJ TH to₀)
    (r : TI → TH.Hom to₀ to₀) :
    grpCoherent (torGlue c).fam r ↔
      ∀ {i j} (p : TJ.Hom i j), c.val p = TH.seq (TH.inv (r i)) (r j) := by
  constructor
  · intro h i j p
    have k : TH.seq (r i) (c.val p) = r j := h p
    rw [← k, ← TH.assoc, TH.backOut, TH.start]
  · intro h i j p
    change TH.seq (r i) (c.val p) = r j
    rw [h p, ← TH.assoc, TH.outBack, TH.start]

/-!
A cocycle of this last form is called a coboundary. Even a nonconstant list of labels may be a coboundary. For instance, assign arbitrary coordinates to the rooms and let each transfer be the change between these coordinates. The criterion concerns simultaneous compatibility over all routes. It does not require the original labels to have been written in a particularly convenient system.
-/

/-!
# 53. Classification by changes of coordinates

Imagine receiving two reports of the transfers between rooms. Each report has a consistent list of labels. There is no guarantee the reporters used the same origins. Comparing the lists entry by entry will reject some pairs that describe the same bundle. We need to solve for the changes of coordinates at the rooms.

A morphism of bundles over J consists of a torsor arrow at each object commuting with every transfer. Equivariance matches the displacements within each fiber. Naturality matches travel between fibers. Because every component is invertible, the result is a bundle isomorphism. To see naturality of the inverse, take the original square at the inverse image of an input, cancel on the source side, and apply the target inverse.

## Why the coordinate model suffices

Formalizing these morphisms as a subtype keeps the component arrows visible. We first show that all bundles equipped with a local choice of origins are represented by coordinate bundles. This statement also specifies which isomorphism realizes the representation.
-/

def torBundleArrow (P : torBundle TJ TH to₀ TX)
    (Q : torBundle TJ TH to₀ TY) :=
  {f : ∀ i, torArrow (P.part i) (Q.part i) //
    grpNatural P.fam Q.fam (fun i => (f i).val.go)}

/-!
**Theorem 53.1 · Coordinate reconstruction.** Given a bundle P and a choice x of origins, there exist a cocycle c and a bundle isomorphism from its coordinate bundle to P. At each i the component sends a to a acting on the chosen origin at i.

**Proof.** Use the measured cocycle of Proposition 52.2. At each object the displayed formula has inverse given by the difference from the chosen origin, by Theorem 49.1. Equivariance is the multiplication law for the action. The naturality square compares the point with coordinate a times the measured label to transport of the point with coordinate a. This square commutes by Theorem 52.1.
-/

theorem torModels (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i) :
    ∃ (c : torCocycle TJ TH to₀) (f : torBundleArrow (torGlue c) P),
      ∀ i a, (f.val i).val.go a = (P.part i).act a (x i) := by
  obtain ⟨c, hc⟩ := torCocycleLaw P x
  let f (i : TI) : torArrow ((torGlue c).part i) (P.part i) :=
    ⟨⟨fun a => (P.part i).act a (x i), (P.part i).diff (x i),
      (P.part i).read (x i), (P.part i).hit (x i)⟩,
      fun a b => (P.part i).mul a b (x i)⟩
  refine ⟨c, ⟨f, ?_⟩, fun _ _ => rfl⟩
  intro i j p a
  change (P.part j).act (TH.seq a (c.val p)) (x j) =
    P.fam.act p ((P.part i).act a (x i))
  rw [hc, torTransfer]

/-!
**Corollary 53.2 · Existence of a coordinate description.** In classical Lean, every such bundle is isomorphic to a coordinate bundle.

**Proof.** Choose one point in each nonempty torsor using classical choice. Theorem 53.1 now provides the cocycle and the isomorphism. The argument does not assert that those points are transported to each other.
-/

theorem torChooseModel (P : torBundle TJ TH to₀ TX) :
    ∃ c : torCocycle TJ TH to₀, Nonempty (torBundleArrow (torGlue c) P) := by
  let x (i : TI) := Classical.choice (P.part i).inhabited
  obtain ⟨c, f, _⟩ := torModels P x
  exact ⟨c, ⟨f⟩⟩

/-!
The step from individual nonemptiness to simultaneous choices matters. In a constructive treatment a given system of local origins, or suitable hypotheses ensuring one, is needed for this particular description. The definition of the bundle itself made no such demand.

## The equation for a gauge transformation

Take coordinate bundles c and d. At room i an equivariant comparison has the form of multiplication on the right by some element r at i, by Lemma 51.4. Follow p from i to j and then compare at j. The net multiplier is c of p times r at j. Compare first and then follow p using the other report. The net multiplier is r at i times d of p. A gauge transformation is a choice of r making these multipliers equal on every arrow.

The next result proves that the single equation per arrow suffices, even though naturality quantifies over every group element in the source fiber.
-/

def torGauge (c d : torCocycle TJ TH to₀) :=
  {r : TI → TH.Hom to₀ to₀ // ∀ {i j} (p : TJ.Hom i j),
    TH.seq (c.val p) (r j) = TH.seq (r i) (d.val p)}

/-!
**Proposition 53.3 · Extending a gauge.** Every gauge from c to d defines a bundle isomorphism whose components multiply on the right by the gauge elements.

**Proof.** Use the right translations from Chapter 51 as the components. At an arbitrary input a the two paths through the naturality square give the respective multipliers preceded by the common factor a. Reassociate to isolate the multipliers and use the gauge equation.
-/

theorem torExtendGauge (c d : torCocycle TJ TH to₀) (r : torGauge c d) :
    ∃ f : torBundleArrow (torGlue c) (torGlue d),
      ∀ i a, (f.val i).val.go a = TH.seq a (r.val i) := by
  refine ⟨⟨fun i => torLoop TH to₀ (r.val i), ?_⟩, fun _ _ => rfl⟩
  intro i j p a
  change TH.seq (TH.seq a (c.val p)) (r.val j) =
    TH.seq (TH.seq a (r.val i)) (d.val p)
  rw [TH.assoc, r.property p, TH.assoc]

/-!
**Proposition 53.4 · Extracting a gauge.** Given a bundle arrow between the coordinate bundles c and d, its component values at the units form a gauge. The components are right multiplication by these values.

**Proof.** The last assertion follows immediately from equivariance and Lemma 51.4. Apply naturality at the unit. The first transport produces the label of c. Its image is therefore that label multiplied by the component value at the target unit. In the other order the component value at the source unit is multiplied by the label of d. Equate the results.
-/

theorem torReadGauge (c d : torCocycle TJ TH to₀)
    (f : torBundleArrow (torGlue c) (torGlue d)) :
    ∃ r : torGauge c d,
      (∀ i, r.val i = (f.val i).val.go (TH.unit to₀)) ∧
      ∀ i a, (f.val i).val.go a = TH.seq a (r.val i) := by
  let r (i : TI) := (f.val i).val.go (TH.unit to₀)
  have h (i : TI) (a : TH.Hom to₀ to₀) :
      (f.val i).val.go a = TH.seq a (r i) :=
    torTranslation TH to₀ _ (f.val i).property a
  refine ⟨⟨r, ?_⟩, fun _ => rfl, h⟩
  intro i j p
  have k : (f.val j).val.go (TH.seq (TH.unit to₀) (c.val p)) =
      TH.seq (r i) (d.val p) := f.property p (TH.unit to₀)
  rw [TH.start, h] at k
  exact k

/-!
**Exercise 53.5 · Uniqueness after extraction.** Prove that two bundle arrows between coordinate bundles with the same value at the unit in each fiber are equal.

**Solution.** In each fiber Lemma 51.4 expresses both maps as right multiplication by the same element. Their arrows agree by Lemma 51.1. Apply function extensionality over the objects and subtype extensionality to disregard the proofs of naturality.
-/

theorem torUnitValues (c d : torCocycle TJ TH to₀)
    (f g : torBundleArrow (torGlue c) (torGlue d))
    (h : ∀ i, (f.val i).val.go (TH.unit to₀) =
      (g.val i).val.go (TH.unit to₀)) : f = g := by
  apply Subtype.ext
  funext i
  apply torArrowExt
  intro a
  exact (torTranslation TH to₀ _ (f.val i).property a).trans
    ((congrArg (TH.seq a) (h i)).trans
      (torTranslation TH to₀ _ (g.val i).property a).symm)

/-!
**Theorem 53.6 · Classification including all comparisons.** The type of gauge transformations from c to d is isomorphic to the type of bundle arrows between their coordinate bundles. A gauge element at i is recovered by evaluating its component at the unit.

**Proof.** Select the extensions and extractions of Propositions 53.3 and 53.4. Extracting from an extension returns the original gauge by the unit law in every fiber. Extending an extraction gives the same component values at all units, hence the same arrow by Exercise 53.5. The recovery formula follows from the extension formula and the unit law. The formal proof uses choice to obtain functions from the existential statements above.
-/

theorem torGaugeIso (c d : torCocycle TJ TH to₀) :
    ∃ e : Iso (torGauge c d) (torBundleArrow (torGlue c) (torGlue d)),
      ∀ r i, ((e.go r).val i).val.go (TH.unit to₀) = r.val i := by
  let F (r : torGauge c d) := Classical.choose (torExtendGauge c d r)
  let R (f : torBundleArrow (torGlue c) (torGlue d)) :=
    Classical.choose (torReadGauge c d f)
  have fe (r : torGauge c d) (i : TI) :
      ((F r).val i).val.go (TH.unit to₀) = r.val i :=
    (Classical.choose_spec (torExtendGauge c d r) i _).trans (TH.start _)
  have re (f : torBundleArrow (torGlue c) (torGlue d)) (i : TI) :
      (R f).val i = (f.val i).val.go (TH.unit to₀) :=
    (Classical.choose_spec (torReadGauge c d f)).1 i
  refine ⟨⟨F, R, ?_, ?_⟩, fe⟩
  · intro r
    exact Subtype.ext (funext fun i => (re (F r) i).trans (fe r i))
  · intro f
    exact torUnitValues c d _ _ (fun i => (fe (R f) i).trans (re f i))

/-!
**Exercise 53.7 · Compose the changes.** Given a gauge r from c to d and a gauge s from d to e, construct a gauge from c to e. Specify the order of multiplication.

**Solution.** Use r followed by s at every room. For any route, associate its c label with r at the target and use the first gauge equation. Reassociate to put the intermediate d label next to s at the target. Apply the second equation and reassociate once more. This yields the product r times s at the source followed by the label of e.
-/

theorem torComposeGauge (c d e : torCocycle TJ TH to₀)
    (r : torGauge c d) (s : torGauge d e) :
    ∃ t : torGauge c e, ∀ i, t.val i = TH.seq (r.val i) (s.val i) := by
  refine ⟨⟨fun i => TH.seq (r.val i) (s.val i), ?_⟩, fun _ => rfl⟩
  intro i j p
  rw [← TH.assoc, r.property p, TH.assoc, s.property p, TH.assoc]

/-!
Taken together, Corollary 53.2 and Theorem 53.6 give a classification that retains automorphisms. Passing to isomorphism classes amounts to asking only whether a gauge exists. This loses exactly the choices of comparison that a classifying groupoid is designed to retain.
-/

/-!
# 54. One room detects all comparisons

The gauge equations of Chapter 53 involve an unknown element in every room. If routes run from a chosen room to all others, we can reduce the problem to a single unknown. The price is a condition for every loop at the chosen room. This condition is simultaneous conjugacy of two homomorphisms. Testing each loop up to an independently chosen conjugation would miss the requirement of a single comparison.

## Start with the loops

Fix a room b. Restriction of a cocycle c to loops at b preserves the unit and the product by definition. In particular it gives a homomorphism from the loop group of J at b to K. For a one-object groupoid, conversely, specifying such a homomorphism is precisely the data of a cocycle. The test on a candidate r at b is that each loop label of c followed by r give the same product as r followed by the corresponding label of d.
-/

def torMatch (c d : torCocycle TJ TH to₀) (b : TI)
    (r : TH.Hom to₀ to₀) : Prop :=
  ∀ p : TJ.Hom b b, TH.seq (c.val p) r = TH.seq r (d.val p)

/-!
**Lemma 54.1 · Simultaneous conjugacy.** The loop test on r holds exactly when every loop label of d is the conjugate of the corresponding label of c by the same r, with inverse of r on the left.

**Proof.** Multiply the loop equation on the left by the inverse of r and cancel on the right side. Conversely substitute the conjugate expression and associate the initial two factors. The product of r with its inverse disappears.
-/

theorem torMatching (c d : torCocycle TJ TH to₀) (b : TI)
    (r : TH.Hom to₀ to₀) :
    torMatch c d b r ↔
      ∀ p : TJ.Hom b b, d.val p = grpConj TH r (c.val p) := by
  unfold torMatch grpConj
  constructor
  · intro h p
    rw [h, ← TH.assoc, TH.backOut, TH.start]
  · intro h p
    rw [h, ← TH.assoc, TH.outBack, TH.start]

/-!
**Exercise 54.2 · Propagation along one route.** If a gauge has value r at b, determine its value at i along any specified route p from b to i.

**Solution.** The gauge equation for p has the unknown as its final factor on the left. Multiply on the left by the inverse of the label of c and cancel. The forced value is the inverse of the c label times r times the d label.
-/

theorem torPropagate (c d : torCocycle TJ TH to₀) (r : torGauge c d)
    (p : TJ.Hom ti tj) :
    r.val tj = TH.seq (TH.inv (c.val p)) (TH.seq (r.val ti) (d.val p)) := by
  rw [← r.property p, ← TH.assoc, TH.backOut, TH.start]

/-!
## Existence and uniqueness across all rooms

For each i let w at i be a chosen route from b to i. Given a successful loop comparison r, use the formula of Exercise 54.2 to specify a value at every i. There is no assumption that the chosen route at b is stationary. The loop equation at that route takes care of it.
-/

def torSpread (c d : torCocycle TJ TH to₀) (b : TI)
    (w : ∀ i, TJ.Hom b i) (r : TH.Hom to₀ to₀) (i : TI) :=
  TH.seq (TH.inv (c.val (w i))) (TH.seq r (d.val (w i)))

/-!
**Theorem 54.3 · A loop comparison extends.** Given the chosen routes w, every r satisfying the loop test extends by torSpread to a gauge with value r at b.

**Proof.** For a route p from i to j, apply the loop test to the route from b to i along w, then p, then the inverse of the chosen route to j. Expand its labels by the cocycle law and Exercise 52.3. Multiply that equation on the right by the label of d on the route to j. On the right side this cancels an inverse. The left side becomes the label of c on the route to i followed by the left side of the desired gauge equation. Cancel this initial factor using the definition of the spread at i. Finally, at b itself the loop test on its chosen route reduces the spread to r.
-/

theorem torSpreadLaw (c d : torCocycle TJ TH to₀) (b : TI)
    (w : ∀ i, TJ.Hom b i) (r : TH.Hom to₀ to₀)
    (test : torMatch c d b r) :
    ∃ g : torGauge c d, g.val = torSpread c d b w r ∧ g.val b = r := by
  refine ⟨⟨torSpread c d b w r, ?_⟩, rfl, ?_⟩
  · intro i j p
    have h := test (TJ.seq (w i) (TJ.seq p (TJ.inv (w j))))
    rw [c.mul, c.mul, d.mul, d.mul, torReverseRoute, torReverseRoute] at h
    have k := congrArg (fun a => TH.seq a (d.val (w j))) h
    simp only [TH.assoc, TH.backOut, TH.finish] at k
    apply grpCancelHead TH (c.val (w i))
    unfold torSpread
    simp only [TH.assoc]
    rw [← TH.assoc (c.val (w i)) (TH.inv _), TH.outBack, TH.start]
    exact k
  · change torSpread c d b w r b = r
    unfold torSpread
    rw [← test, ← TH.assoc, TH.backOut, TH.start]

/-!
**Proposition 54.4 · The extension is unique.** If two gauges have the same value at b and routes w are given to all rooms, the gauges are equal.

**Proof.** At i propagate both base values along the same chosen route using Exercise 54.2. The expressions are identical after substituting the assumed equality at b. Apply extensionality to the functions and then to the subtypes.
-/

theorem torSingleRoom (c d : torCocycle TJ TH to₀) (b : TI)
    (w : ∀ i, TJ.Hom b i) (g h : torGauge c d)
    (eq : g.val b = h.val b) : g = h := by
  apply Subtype.ext
  funext i
  rw [torPropagate c d g (w i), torPropagate c d h (w i), eq]

/-!
**Corollary 54.5 · Classification over a connected base with routes.** Two coordinate bundles over J are isomorphic exactly when their loop homomorphisms at b are simultaneously conjugate.

**Proof.** Extract a gauge from any given comparison by Proposition 53.4. Its value at b passes the loop test by the gauge equation, hence gives the simultaneous conjugation by Lemma 54.1. In the other direction turn the conjugation into the loop test. Theorem 54.3 extends this test to a gauge and Proposition 53.3 produces the required isomorphism.
-/

theorem torHolonomy (c d : torCocycle TJ TH to₀) (b : TI)
    (w : ∀ i, TJ.Hom b i) :
    Nonempty (torBundleArrow (torGlue c) (torGlue d)) ↔
      ∃ r, ∀ p : TJ.Hom b b, d.val p = grpConj TH r (c.val p) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨g, _⟩ := torReadGauge c d f
    exact ⟨g.val b, (torMatching c d b _).mp (fun p => g.property p)⟩
  · rintro ⟨r, h⟩
    obtain ⟨g, _⟩ := torSpreadLaw c d b w r ((torMatching c d b r).mpr h)
    obtain ⟨f, _⟩ := torExtendGauge c d g
    exact ⟨f⟩

/-!
For a base with one object this classifies bundles by homomorphisms up to conjugation. For a single bundle, set d equal to c. The possible values at b then form the centralizer of the image of the loop homomorphism, meaning the elements commuting with every element of that image. Theorems 53.6 and 54.3 and Proposition 54.4 identify these elements one for one with bundle automorphisms. Taking a set of isomorphism classes discards all of them.

## Two systems on a single dial

Use the one-object groupoid of Boolean permutations from Chapter 27 both for the routes and for the displacements. There are two immediate cocycles. One labels every route by the identity. The other uses the route itself as its label. Both satisfy the two cocycle laws. In the first case the product of two identity arrows is the identity, and in the second case the laws hold by definition.
-/

def torTrivial (J : GrpBase.{u,u} TI) (H : GrpBase.{u,u} TB) (o : TB) :
    torCocycle J H o :=
  ⟨fun _ => H.unit o, fun _ => rfl, fun _ _ => (H.start _).symm⟩

def torTwisted : torCocycle (grpOne Bool) (grpOne Bool) () :=
  ⟨fun p => p, fun _ => rfl, fun _ _ => rfl⟩

/-!
**Exercise 54.6 · Obstruction to a compatible zero.** Show that the bundle of the second cocycle has no coherent section.

**Solution.** A coherent point r in the single fiber would satisfy the correction equation of Theorem 52.6 on the swap. That equation would express the swap as the inverse of r multiplied by r, which is the identity. Evaluating at false distinguishes these two permutations.
-/

theorem torNoSection :
    ¬ ∃ r, grpCoherent (torGlue torTwisted).fam r := by
  rintro ⟨r, h⟩
  have hs := (torCorrection torTwisted r).mp h (i := ()) (j := ()) grpSwap
  rw [(grpOne Bool).backOut] at hs
  have bad : true = false := congrArg (fun e : Iso Bool Bool => e.go false) hs
  cases bad

/-!
**Counterexample 54.7 · The same fiber is insufficient.** The two Boolean systems have the same regular torsor at the unique object and admit no bundle isomorphism from the first to the second.

**Proof.** The two fibers have identical definitions. If a comparison existed, a single group element would conjugate the trivial labels to the labels of the second system by Corollary 54.5. Apply this equation to the swap. Every conjugate of the identity equals the identity, by the unit and inverse laws. Once again the image of false gives a contradiction.
-/

theorem torDistinctBundles :
    let c := torTrivial (grpOne Bool) (grpOne Bool) ()
    (torGlue c).part () = (torGlue torTwisted).part () ∧
      ¬ Nonempty (torBundleArrow (torGlue c) (torGlue torTwisted)) := by
  intro c
  refine ⟨rfl, ?_⟩
  intro h
  obtain ⟨r, hr⟩ := (torHolonomy c torTwisted ()
    (fun _ => grpId Bool)).mp h
  have eq := hr grpSwap
  change grpSwap = (grpOne Bool).seq ((grpOne Bool).inv r)
    ((grpOne Bool).seq ((grpOne Bool).unit ()) r) at eq
  rw [(grpOne Bool).start, (grpOne Bool).backOut] at eq
  have bad : true = false := congrArg (fun e : Iso Bool Bool => e.go false) eq
  cases bad

/-!
The swap of Chapter 2 has returned as an obstruction to making compatible choices. We measured it on a loop, identified how the measurement changes with coordinates, and proved that this information classifies the entire connected system when the needed local choices are supplied. The result concerns groupoid-indexed bundles of sets. Higher base paths acting on higher fibers would require further coherence information beyond the cocycle equations used here.
-/

/-!
# 55. Choosing witnesses

When choosing origins in a family of torsors we encountered several uses of the word choose. A construction might accept a list of origins as part of its input. A theorem might assert that some list exists. A much stronger demand is a rule that selects an origin inside every inhabited type and respects all identifications. We now separate these questions by looking closely at the sorts of the witnesses.

## Reading the quantifiers

Suppose for each index i we have a type B i of candidates. For a candidate x the type R i x specifies the certificates that make x acceptable. A local answer consists of x and its certificate. If we have an operation giving such a pair for every i, we already have all the choices needed to build a function. Read off the first components and use the second components to certify the results.

The next definitions describe two organizations of the same data. A local table gives a pair at each index. A global table consists of a section and a section of certificates for its values. In this chapter the index, candidates and certificates are small types. A generalization can raise their universe levels separately by adjusting the level of each total space.
-/

def logiLocal {I : Type} (B : I → Type) (R : (i : I) → B i → Type) :=
  (i : I) → Sigma (R i)

def logiGlobal {I : Type} (B : I → Type) (R : (i : I) → B i → Type) :=
  Sigma (fun f : (i : I) → B i => (i : I) → R i (f i))

/-!
**Theorem 55.1 · Constructive choice.** For any B and R the type of local tables is isomorphic to the type of global tables. The forward map takes the first component at each index for its section.

**Proof.** Send a local table t to the section of its first components together with the section of its second components. The dependence in the second section is exactly the one required by the first. To return, pair the value of the global section at i with the certificate there. At each index the reconstructed pair has the same two projections as the original pair, so function extensionality gives the first inverse law. Opening a global pair shows that the reverse composite simply reconstructs it.
-/

theorem logiRearrange {I : Type} (B : I → Type) (R : (i : I) → B i → Type) :
    ∃ e : Iso (logiLocal B R) (logiGlobal B R),
      ∀ t i, (e.go t).1 i = (t i).1 := by
  refine ⟨⟨fun t => ⟨fun i => (t i).1, fun i => (t i).2⟩,
    fun g i => ⟨g.1 i, g.2 i⟩, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro t
    funext i
    rfl
  · rintro ⟨f,c⟩
    rfl

/-!
**Exercise 55.2 · Can the certificates matter?** Give an example in which the sections of candidates agree but the global tables are different. Then identify a hypothesis on the certificate types under which the candidate section determines the whole table.

**Solution.** Use one key, one possible candidate and a Boolean certificate. The two constant certificate sections differ at the only key. An equality of their tables would give equality of the Boolean results by evaluation. In general assume every certificate type is a mere proposition. Open the two pairs, substitute equality of their first components and compare the certificate sections pointwise. Each value is unique, so function extensionality and the pair constructor identify the tables.
-/

theorem logiEvidence :
    (∃ p q : logiGlobal (fun _ : Unit => Unit) (fun _ _ => Bool),
      p.1 = q.1 ∧ p ≠ q) ∧
    ∀ (I : Type) (B : I → Type) (R : (i : I) → B i → Type),
      (∀ i x (s t : R i x), s = t) →
      ∀ p q : logiGlobal B R, p.1 = q.1 → p = q := by
  constructor
  · refine ⟨⟨fun _ => (), fun _ => false⟩,
      ⟨fun _ => (), fun _ => true⟩, rfl, ?_⟩
    intro h
    have fail : false = true := congrArg
      (fun p : logiGlobal (fun _ : Unit => Unit) (fun _ _ => Bool) =>
        p.2 ()) h
    cases fail
  · rintro I B R thin ⟨f,s⟩ ⟨g,t⟩ h
    change f = g at h
    cases h
    exact congrArg (Sigma.mk f) (funext fun i => thin i (f i) (s i) (t i))

/-!
## When the input is only an assertion

The usual set-level axiom of choice in univalent foundations has a different input. For a family of sets indexed by a set, assume at every index the propositional truncation of the fiber. Conclude the propositional truncation of the type of sections. One cannot form the table in Theorem 55.1 merely by projecting these truncated inputs. Their elimination rule requires a suitable target at each use.

For Lean calculations write Nonempty T for the proposition that T has an element. A proof can be opened when proving a proposition. Here every small native type is a set in the sense of Proposition 9.2. We use logiChoice for the corresponding statement at the lowest universe. We will keep this principle as a hypothesis wherever it is needed. Its stronger variant logiPicker asks for a function that takes a type and a proof of inhabitation to an actual element.
-/

def logiChoice : Prop :=
  ∀ (I : Type) (B : I → Type), (∀ i, Nonempty (B i)) →
    Nonempty ((i : I) → B i)

def logiPicker := (T : Type) → Nonempty T → T

/-!
**Proposition 55.3 · A uniform picker would suffice.** If a uniform picker is given, then logiChoice holds.

**Proof.** For the supplied family and each index i pass B i and its proof of inhabitation to the picker. The resulting function of i is a section. Present it as a witness of the required Nonempty statement.
-/

theorem logiFromPicker (pick : logiPicker) : logiChoice := by
  intro I B h
  exact ⟨fun i => pick (B i) (h i)⟩

/-!
Chapter 18 explains the obstruction to interpreting a uniform picker in a univalent universe. A swap of an inhabited pair would have to preserve the picked point. Even a set-level choice principle as above has its index restricted to a set, while the entire univalent universe containing the pair fails that condition. In native Lean one can instead supply the noncomputable operation Classical.choice. The implication just proved did not supply that operation.

**Exercise 55.4 · Two independent assertions.** Prove the choice statement for a family indexed by Bool without invoking general choice. Locate the point where finiteness is used.

**Solution.** The desired result is a proposition, so we can open the two given proofs of inhabitation at false and true. Build a section by Boolean elimination, returning each selected value in the appropriate branch. The proof used a fixed finite list of eliminations inside one proposition. An arbitrary index type supplies no such list.
-/

theorem logiTwoKeys (B : Bool → Type) (h : ∀ i, Nonempty (B i)) :
    Nonempty ((i : Bool) → B i) := by
  obtain ⟨a⟩ := h false
  obtain ⟨b⟩ := h true
  refine ⟨?_⟩
  intro i
  cases i
  · exact a
  · exact b

/-!
## A choice of preimages

Say that a surjection splits if it has a right inverse. We take surjectivity to mean that each target merely has a preimage. Splitting demands a single function that acts at all targets, with its existence again asserted in Prop. This is a useful alternative form of the set-level choice principle.
-/

def logiSplit : Prop :=
  ∀ (X I : Type) (p : X → I), (∀ i, ∃ x, p x = i) →
    ∃ s : I → X, ∀ i, p (s i) = i

/-!
**Lemma 55.5 · Choice splits surjections.** Under logiChoice every small surjection splits.

**Proof.** For each target i use the subtype of points x with p x equal to i. The given surjectivity statement at i yields a proof that this subtype is inhabited. Apply choice to the family of these subtypes. Since our goal is an existential proposition, open the resulting proof to take a section of the family. Project the chosen elements to X. Their attached proofs state exactly the right inverse equations.
-/

theorem logiChooseFiber (ac : logiChoice) : logiSplit := by
  intro X I p h
  have each (i : I) : Nonempty {x // p x = i} := by
    obtain ⟨x, hx⟩ := h i
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨f⟩ := ac I (fun i => {x // p x = i}) each
  exact ⟨fun i => (f i).val, fun i => (f i).property⟩

/-!
**Theorem 55.6 · Choice and splitting are equivalent.** The two propositions logiChoice and logiSplit imply each other.

**Proof.** Use Lemma 55.5 in the forward direction. Conversely take a family B with inhabited fibers. The projection from its total space to the index type is surjective since the goal at each index merely asks for existence of a pair. Split this map. At an index i the resulting section gives a pair whose first projection equals i. Its second component lies over that first projection. Transport the component along the supplied equality to place it in B i. This produces a section of B and hence the required proof of inhabitation.
-/

theorem logiChoiceIff : logiChoice ↔ logiSplit := by
  refine ⟨logiChooseFiber, ?_⟩
  intro split I B h
  have surj (i : I) : ∃ p : Sigma B, p.1 = i := by
    obtain ⟨x⟩ := h i
    exact ⟨⟨i,x⟩, rfl⟩
  obtain ⟨s, hs⟩ := split (Sigma B) I Sigma.fst surj
  exact ⟨fun i => move B (hs i) (s i).2⟩

/-!
**Exercise 55.7 · The empty family of keys.** Show that a family over Empty has an inhabited type of sections, and that any two sections agree, with no hypotheses on the fibers.

**Solution.** Define the function by eliminating its impossible input. For equality, apply function extensionality. At a proposed key the same elimination proves the requested equality. This boundary case indicates why a section does not, on its own, give an element of the total space. One must first supply a key.
-/

theorem logiNoKeys (B : Empty → Type) :
    Nonempty ((i : Empty) → B i) ∧
    ∀ f g : (i : Empty) → B i, f = g := by
  refine ⟨⟨fun i => nomatch i⟩, ?_⟩
  intro f g
  funext i
  exact nomatch i

/-!
# 56. Decisions, stability and finite search

A search has produced no result yet. A colleague assures you that it cannot run forever. Which mathematical assertion about the existence of a result has been proved? The difference between supplying a method, ruling out a negative answer and exhibiting a witness is important whenever proofs are meant to give constructions.

## Three logical forms

For a proposition P a decision is data specifying either a proof of P or a refutation of P, where a refutation takes any proof of P to a contradiction. Lean uses the type Decidable P with constructors isTrue and isFalse. The assertion P or its negation is a proposition in Lean. Its two alternatives can be used freely inside proofs of propositions. The decision type additionally supports computing a value by case analysis.

Call P stable if double negation of P implies P. Negative information behaves well under this operation. A positive existential statement requires more care.
-/

def logiStable (P : Prop) : Prop := (¬ ¬ P) → P

def logiAnswer {P : Prop} (d : Decidable P) : Bool :=
  match d with
  | .isTrue _ => true
  | .isFalse _ => false

/-!
**Lemma 56.1 · Correctness of the answer bit.** For any given decision of P, its answer is true exactly when P holds.

**Proof.** In the positive branch the decision contains a proof of P and the answer reduces to true. In the negative branch the answer is false, so a claim that it is true is impossible. Conversely a proof of P would contradict the stored refutation. This supplies both implications in each branch.
-/

theorem logiBit {P : Prop} (d : Decidable P) : logiAnswer d = true ↔ P := by
  cases d with
  | isTrue p => exact ⟨fun _ => p, fun _ => rfl⟩
  | isFalse np =>
    exact ⟨(fun h => by cases h), fun p => False.elim (np p)⟩

/-!
**Proposition 56.2 · Three stable classes.** Negations are stable. Any proposition with a given decision is stable. A universally quantified family of stable propositions is stable.

**Proof.** For the first assertion assume a refutation of double negation of P. A proof of P would produce that double negation by application to any refutation, so P is refuted. For the second inspect the decision. Accept the positive answer and use the given double negation to rule out the negative one. For the third suppose the universal statement cannot be refuted. At a fixed index any refutation of that particular instance would refute the universal statement by evaluation. Hence each instance is doubly negated. Apply its own stability at that index.
-/

theorem logiStableLaws (P : Prop) (R : A → Prop) :
    logiStable (¬ P) ∧ (Decidable P → logiStable P) ∧
      ((∀ a, logiStable (R a)) → logiStable (∀ a, R a)) := by
  refine ⟨fun nnn p => nnn (fun np => np p), ?_, ?_⟩
  · intro d nn
    cases d with
    | isTrue p => exact p
    | isFalse np => exact False.elim (nn np)
  · intro h nn a
    exact h a (fun nr => nn (fun all => nr (all a)))

/-!
**Exercise 56.3 · Double negation of the alternatives.** Give a proof without cases on P that the disjunction of P and its negation cannot be refuted. Deduce that stability of this particular disjunction implies the disjunction itself.

**Solution.** Suppose a refutation r of the disjunction is supplied. A proof p of P would give the left alternative and contradict r. Thus we have proved the negation of P. This yields the right alternative, again contradicting r. Applying the proposed stability to the resulting double negation gives the disjunction. No branch of P was selected during the first proof.
-/

theorem logiTwice (P : Prop) :
    (¬ ¬ (P ∨ ¬ P)) ∧ (logiStable (P ∨ ¬ P) → P ∨ ¬ P) := by
  have nn : ¬ ¬ (P ∨ ¬ P) := by
    intro r
    have np : ¬ P := fun p => r (.inl p)
    exact r (.inr np)
  exact ⟨nn, fun h => h nn⟩

/-!
**Corollary 56.4 · A global change of logic.** Stability of all propositions is equivalent to the law of excluded middle for all propositions.

**Proof.** Assume every proposition stable and apply Exercise 56.3 to each disjunction. Conversely assume excluded middle for P and a double negation of P. In the positive branch we have the result. In the negative branch double negation yields a contradiction. The whole proof has a propositional goal.
-/

theorem logiClassicalIff :
    (∀ P : Prop, logiStable P) ↔ ∀ P : Prop, P ∨ ¬ P := by
  constructor
  · exact fun h P => (logiTwice P).2 (h _)
  · intro em P nn
    cases em P with
    | inl p => exact p
    | inr np => exact False.elim (nn np)

/-!
## A terminating search

For a concrete source of decisions, take a list of candidates and a test returning a Boolean. Search from the head. If a candidate passes, return that candidate tagged with some. Otherwise continue with the remaining list. Return none at the empty list. This definition specifies the witness when there are many successes. A permutation of the input list can change that witness.
-/

def logiFind (test : A → Bool) : List A → Option A
  | [] => none
  | a :: tail => if test a then some a else logiFind test tail

/-!
**Lemma 56.5 · Positive evidence.** If the search returns some a, then a is a member of the list and its test is true.

**Proof.** Induct on the list. The empty list cannot produce a witness. When the head fails, the returned answer comes from the tail, so the induction hypothesis gives success and membership there. Include that member in the whole list. When the head passes, injectivity of the constructor some identifies the proposed witness with the head, which has both required properties.
-/

theorem logiFound (test : A → Bool) (xs : List A) (a : A)
    (h : logiFind test xs = some a) : a ∈ xs ∧ test a = true := by
  induction xs with
  | nil => cases h
  | cons b tail ih =>
    cases hb : test b with
    | false =>
      simp only [logiFind, hb, Bool.false_eq_true, ite_false] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    | true =>
      simp only [logiFind, hb, ite_true, Option.some.injEq] at h
      cases h
      exact ⟨List.mem_cons_self, hb⟩

/-!
**Theorem 56.6 · A negative answer has a specification.** The search returns none exactly when every member of the list fails the test.

**Proof.** An empty list satisfies both conditions. For a nonempty list whose head passes, the answer is a witness and the universal condition fails at that head. If the head fails, absence of a result is equivalent to absence of a result in the tail. By induction this is exactly failure at each entry of the tail. Together with the failed head this says that all members fail. Conversely restrict a universal failure statement to the tail.
-/

theorem logiAbsent (test : A → Bool) (xs : List A) :
    logiFind test xs = none ↔ ∀ a ∈ xs, test a = false := by
  induction xs with
  | nil => simp [logiFind]
  | cons b tail ih =>
    cases h : test b with
    | false => simp [logiFind, h, ih]
    | true => simp [logiFind, h]

/-!
**Exercise 56.7 · Recovering a witness from double negation.** Given a list, a Boolean test and the double negation of existence of a passing member, prove that the search returns a witness with both certificates. Where does the argument use the bound on the search?

**Solution.** Inspect the output of the terminating search. If it returns a value, apply Lemma 56.5. If it returns none, Theorem 56.6 gives failure at every member, contradicting the double negation. The finite list made it possible to inspect a completed optional answer. An unbounded enumeration would require a separate justification of termination before making this case distinction.
-/

theorem logiBounded (test : A → Bool) (xs : List A)
    (nn : ¬ ¬ ∃ a, a ∈ xs ∧ test a = true) :
    ∃ a, logiFind test xs = some a ∧ a ∈ xs ∧ test a = true := by
  cases h : logiFind test xs with
  | some a => exact ⟨a, rfl, logiFound test xs a h⟩
  | none =>
    apply False.elim
    apply nn
    rintro ⟨a, mem, pass⟩
    have fail := (logiAbsent test xs).mp h a mem
    rw [pass] at fail
    cases fail

/-!
**Exercise 56.8 · A list is extra information.** Give two lists with exactly the same members such that searching them with the same test returns different answers.

**Solution.** Take the two Booleans in one order and in the opposite order. Both lists contain each Boolean by the two cases of the Boolean type. With a constantly successful test the returned candidate is the first element. The two results therefore differ. This is one reason that a procedure for choosing from an ordered list does not immediately induce a choice from a mere subset.
-/

theorem logiOrder :
    (∀ b : Bool, b ∈ [false,true] ↔ b ∈ [true,false]) ∧
    logiFind (fun _ => true) [false,true] ≠
      logiFind (fun _ => true) [true,false] := by
  constructor
  · intro b
    cases b <;> simp
  · decide

/-!
# 57. Decidable identity and Hedberg’s argument

Suppose we could decide for any two points whether they are equal. Might there still be many paths joining them? A successful test seems to supply just one path and say nothing about the others. In intensional type theory a function making such decisions over all pairs must interact with changes of endpoint. That interaction is strong enough to force uniqueness.

## From decisions to constant endomaps

Here a decision for a type T means either an element of T or a function from T to the empty type. In particular, deciding a path type in this sense requires a path in the positive case. A function f from T to T is weakly constant when for any two inputs its outputs are equal. This definition makes sense on an empty type. It asks for no distinguished element in advance.

Given a decision, define an endomap by returning the selected element whenever the decision was positive. If it was negative, any input supplies a contradiction. The resulting endomap is weakly constant. We first check this part on arbitrary native types.
-/

def logiDecision (T : Type u) := Sum T (T → Empty)

def logiCollapse {T : Type u} (d : logiDecision T) (a : T) : T :=
  match d with
  | .inl t => t
  | .inr r => nomatch r a

def logiWeak {T : Type u} (f : T → T) : Prop := ∀ a b, f a = f b

/-!
**Lemma 57.1 · Ignoring the input.** Every decision of T gives a weakly constant endomap of T via logiCollapse.

**Proof.** In the branch with a selected point both outputs reduce to that same point. In the refuting branch apply the refutation to the first input, obtaining an element of Empty. Eliminate it to prove the equality.
-/

theorem logiIgnore {T : Type u} (d : logiDecision T) :
    logiWeak (logiCollapse d) := by
  intro a b
  cases d with
  | inl t => rfl
  | inr r => exact nomatch r a

/-!
**Exercise 57.2 · A weaker input suffices.** Suppose one is given a function taking any proof of double negation of inhabitation of T to an actual element of T. Produce a weakly constant endomap.

**Solution.** Each input a gives a proof of double negation by sending a refutation of inhabitation to its value on the witness a. Feed that proof to the supplied function. For two inputs these proofs coincide by proof irrelevance, so the outputs agree. In the higher argument function extensionality similarly makes a negation a mere proposition, since two functions into the empty type agree pointwise by elimination of their putative values.
-/

theorem logiWeaker {T : Type u} (s : (¬ ¬ Nonempty T) → T) :
    ∃ f : T → T, logiWeak f := by
  let f : T → T := fun a => s (fun r => r ⟨a⟩)
  refine ⟨f, ?_⟩
  intro a b
  exact congrArg s (Subsingleton.elim _ _)

/-!
## The step supplied by path induction

We now give the argument in intensional type theory with its own identity types. Fix x. Suppose for each y we have a weakly constant endomap F at y of the paths from x to y. The family varies dependently in y. Let a be its value at x on reflexivity, which might be a nontrivial loop. For any path p from x to y, the value of F on p agrees with a followed by p.

To see the last assertion, eliminate p with y free. At the reflexive path the two sides are a and a followed by reflexivity, identified by the right unit law. This proof never assumes that a is reflexive. Now take parallel paths p and q. Weak constancy identifies their images, so a followed by p agrees with a followed by q. Prepend the inverse of a and cancel. Hence p equals q. Applying this argument at each x with the weakly constant endomaps above proves Hedberg’s theorem. Decidable identity makes a type a set.

This proof deals with the identity types of the higher theory. An immediate Lean proof about native equality would merely repeat Proposition 9.2. We instead test the argument in the groupoids of Chapter 20. The step obtained from path induction will be exhibited as an explicit naturality hypothesis, so we can tell when it is missing.

## The groupoid calculation

Fix a groupoid G with objects in LO and a source x. For each y let F at y be an endomap of the arrows from x to y. Call it natural here when applying F after appending an arrow q gives the same result as appending q after applying F. We only vary the target.
-/

variable {LO : Type gv}

def logiNatural (G : GrpBase LO) (x : LO)
    (F : ∀ y, G.Hom x y → G.Hom x y) : Prop :=
  ∀ y z (p : G.Hom x y) (q : G.Hom y z),
    F z (G.seq p q) = G.seq (F y p) q

/-!
**Proposition 57.3 · One loop determines every value.** For natural F, its value on an arrow p is the composite of its value at the unit with p.

**Proof.** Apply naturality to the unit at x followed by p. The unit law on the left removes the initial stationary step. The right side is the required expression.
-/

theorem logiAtUnit (G : GrpBase LO) (x : LO)
    (F : ∀ y, G.Hom x y → G.Hom x y) (h : logiNatural G x F)
    (y : LO) (p : G.Hom x y) :
    F y p = G.seq (F x (G.unit x)) p := by
  have r := h x y (G.unit x) p
  rw [G.start] at r
  exact r

/-!
**Exercise 57.4 · The converse.** Construct a natural endomap family from an arbitrary loop a at x and calculate its value on the unit.

**Solution.** Prepend a to every arrow. Naturality says exactly that a followed by the composite of p and q is the composite of a followed by p, then q. This is associativity in reverse. The value on the unit reduces to a by the final unit law.
-/

theorem logiPrepend (G : GrpBase LO) (x : LO) (a : G.Hom x x) :
    ∃ F : ∀ y, G.Hom x y → G.Hom x y,
      logiNatural G x F ∧ F x (G.unit x) = a := by
  refine ⟨fun _ p => G.seq a p, ?_, G.finish a⟩
  exact fun _ _ p q => (G.assoc a p q).symm

/-!
**Theorem 57.5 · Cancellation after collapse.** Suppose F is natural from x and weakly constant at each target. Then any two parallel arrows starting at x are equal.

**Proof.** Compare the images of p and q by weak constancy. Rewrite both sides by Proposition 57.3. Cancel the common initial loop by Exercise 20.2. The argument uses no assumption that F preserves units.
-/

theorem logiHedberg (G : GrpBase LO) (x : LO)
    (F : ∀ y, G.Hom x y → G.Hom x y) (h : logiNatural G x F)
    (w : ∀ y, logiWeak (F y)) (y : LO) (p q : G.Hom x y) : p = q := by
  have r := w y p q
  rw [logiAtUnit G x F h y p, logiAtUnit G x F h y q] at r
  exact grpCancelHead G _ p q r

/-!
**Corollary 57.6 · A test for naturality.** For any supplied decisions of the arrows from x to every target, the associated collapse maps are natural exactly when all parallel arrows from x agree.

**Proof.** If natural, they satisfy the hypotheses of Theorem 57.5 by Lemma 57.1. Conversely every proposed naturality square compares two arrows with the same source and target. Uniqueness of those arrows supplies its equality.
-/

theorem logiDecisions (G : GrpBase LO) (x : LO)
    (d : ∀ y, logiDecision (G.Hom x y)) :
    logiNatural G x (fun y => logiCollapse (d y)) ↔
      ∀ y (p q : G.Hom x y), p = q := by
  constructor
  · intro h
    exact logiHedberg G x _ h (fun y => logiIgnore (d y))
  · intro unique y z p q
    exact unique z _ _

/-!
**Exercise 57.7 · Spot the missing hypothesis.** Suppose some loop a at x is different from the unit. Prove that no decisions at the targets can make the resulting collapse maps natural. Explain how an individual arrow type at x can still have a decision.

**Solution.** If the maps were natural, Corollary 57.6 at x would identify a with the unit, contradicting the assumption. Yet the arrow type from x to itself has a decision by exhibiting the unit. Deciding an isolated type demands no compatibility with changes of target. When the arrow types are the actual identity types of intensional type theory, path induction supplies the comparison which rules out this situation for a dependent decision family.
-/

theorem logiLoopTest (G : GrpBase LO) (x : LO) (a : G.Hom x x)
    (ne : a ≠ G.unit x) :
    Nonempty (logiDecision (G.Hom x x)) ∧
    ∀ d : ∀ y, logiDecision (G.Hom x y),
      ¬ logiNatural G x (fun y => logiCollapse (d y)) := by
  refine ⟨⟨Sum.inl (G.unit x)⟩, ?_⟩
  intro d h
  exact ne ((logiDecisions G x d).mp h x a (G.unit x))

/-!
# 58. Two subsets and the price of choice

Suppose a system receives a nonempty subset of the Booleans and must return one of its members. If the subset is supplied as a list, finite search seems to settle the problem. This time it arrives as a predicate with a mere assertion of inhabitation. The system must give equal answers on equal predicates. Can this modest request really have consequences for an arbitrary proposition P?

## Hiding a proposition in a pair of sets

Use two subsets. The left subset accepts false unconditionally and also accepts any Boolean if P holds. The right subset has the same description with true as its unconditional member. Both are inhabited before we know anything about P. If P holds the two subsets coincide. If they have a common member we can recover P, because a single Boolean cannot be both of the distinct unconditional members.
-/

def logiLeft (P : Prop) (b : Bool) : Prop := b = false ∨ P

def logiRight (P : Prop) (b : Bool) : Prop := b = true ∨ P

/-!
**Lemma 58.1 · Reading the intersection.** The two subsets have a common member exactly when P holds.

**Proof.** Take a common member and split its two membership proofs. Any branch that gives P settles the question. In the only remaining branch the Boolean is equal both to false and to true. Reversing its first equality and appending the second contradicts distinctness of the constructors. Conversely if P holds, false belongs to both subsets.
-/

theorem logiMeet (P : Prop) :
    (∃ b, logiLeft P b ∧ logiRight P b) ↔ P := by
  constructor
  · rintro ⟨b, l, r⟩
    cases l with
    | inr h => exact h
    | inl e =>
      cases r with
      | inr h => exact h
      | inl f =>
        have fail : false = true := e.symm.trans f
        cases fail
  · exact fun h => ⟨false, .inl rfl, .inr h⟩

/-!
**Lemma 58.2 · Reading equality.** The two predicates are equal exactly when P holds.

**Proof.** If the predicates agree, false lies in both since it lies in the left subset. Apply Lemma 58.1. Conversely when P holds each membership assertion is true by the second alternative. The predicates are therefore pointwise logically equivalent. Use the predicate identity principle of Theorem 4.1 to turn this into an equality of predicates.
-/

theorem logiCoincide (P : Prop) : logiLeft P = logiRight P ↔ P := by
  constructor
  · intro h
    apply (logiMeet P).mp
    refine ⟨false, .inl rfl, ?_⟩
    rw [← h]
    exact .inl rfl
  · intro p
    apply (predicateIdentity _ _).mpr
    exact fun _ => ⟨fun _ => .inr p, fun _ => .inr p⟩

/-!
## Compatibility makes the difference

We could always pick false for the left subset and true for the right subset. These answers would pass both membership tests. But when P is true they would assign different outputs to the very same subset. A pair of choices is compatible when equality of the two predicates forces equality of the two chosen Booleans.
-/

def logiCompatible (P : Prop) (a b : Bool) : Prop :=
  logiLeft P a ∧ logiRight P b ∧ (logiLeft P = logiRight P → a = b)

/-!
**Theorem 58.3 · A Boolean decision procedure.** Given compatible choices a and b, the proposition P holds exactly when a equals b.

**Proof.** Given P use Lemma 58.2 to identify the predicates and apply the compatibility condition. Conversely, if the choices agree, the shared value belongs to both predicates by the two membership conditions. Apply Lemma 58.1.
-/

theorem logiRead {P : Prop} {a b : Bool} (h : logiCompatible P a b) :
    P ↔ a = b := by
  constructor
  · exact fun p => h.2.2 ((logiCoincide P).mpr p)
  · intro e
    cases e
    exact (logiMeet P).mp ⟨a,h.1,h.2.1⟩

/-!
**Exercise 58.4 · The exact local principle.** Show that the mere existence of a compatible pair for a fixed P is equivalent to the disjunction of P and its negation.

**Solution.** Open the existential statement within the propositional goal. Equality of the chosen Booleans is decidable. If equal, read off P from Theorem 58.3. Otherwise P would force equality and is therefore refuted. Conversely, given P select false twice. Given a refutation select false and true, and use Lemma 58.2 to rule out the equality hypothesis in the compatibility requirement.
-/

theorem logiPairIff (P : Prop) :
    (∃ a b, logiCompatible P a b) ↔ P ∨ ¬ P := by
  constructor
  · rintro ⟨a,b,h⟩
    by_cases eq : a = b
    · exact .inl ((logiRead h).mpr eq)
    · exact .inr (fun p => eq ((logiRead h).mp p))
  · intro em
    cases em with
    | inl p => exact ⟨false,false,.inl rfl,.inr p,fun _ => rfl⟩
    | inr np =>
      exact ⟨false,true,.inl rfl,.inl rfl,
        fun h => False.elim (np ((logiCoincide P).mp h))⟩

/-!
## From set-level choice to a compatible pair

Index a family by all inhabited Boolean subsets. The fiber of U is the subtype of Booleans satisfying U. A section picks a Boolean in each inhabited subset. It is a function on a type of subsets, so it respects equality of the subsets. This last step is the reason for working with the subsets themselves as indices. Indexing two independent choices by false and true, as in Exercise 55.4, would give no reason for the answers to agree.

In Lean the predicate type Bool to Prop lives in the lowest universe of types. In a predicative univalent setting, the collection of all small mere propositions can live one universe higher. We must assume choice with a sufficiently large index universe for this argument, or separately justify a smaller presentation of the index. Univalence on mere propositions gives equality from logical equivalence. Function extensionality then identifies predicates. The type of mere propositions is a set because the equivalences between two mere propositions form a mere proposition. Indeed maps into a mere proposition agree pointwise, and being an equivalence is a mere property. Consequently the predicate space is a set by function extensionality, and adjoining a mere inhabitation condition preserves that level by the pair path description. The fibers here are subsets of a two-point set and hence sets as well.
-/

def logiSubset := {U : Bool → Prop // ∃ b, U b}

def logiSelect : Prop :=
  ∃ pick : logiSubset → Bool, ∀ S : logiSubset, S.val (pick S)

/-!
**Proposition 58.5 · Selection from inhabited Boolean subsets.** The principle logiChoice implies logiSelect.

**Proof.** Form the indicated family of subtypes of Bool. At each index use its inhabitation proof to show the subtype is nonempty. Apply logiChoice to obtain merely a section of the family. Open this assertion inside the existential goal. Project the chosen Boolean and retain the membership certificate as the second part of the answer.
-/

theorem logiSubsetChoice (ac : logiChoice) : logiSelect := by
  let B (S : logiSubset) := {b : Bool // S.val b}
  have inhabited (S : logiSubset) : Nonempty (B S) := by
    obtain ⟨b, h⟩ := S.property
    exact ⟨⟨b,h⟩⟩
  obtain ⟨s⟩ := ac logiSubset B inhabited
  exact ⟨fun S => (s S).val, fun S => (s S).property⟩

/-!
**Lemma 58.6 · Selection respects overlap.** If logiSelect holds, then for every proposition P a compatible pair of choices exists.

**Proof.** Package the left predicate with false as a witness of inhabitation and the right predicate with true as a witness. Apply the same selector to both packages. The selector law supplies the two memberships. Equality of the underlying predicates gives equality of the packages because the additional fields are proofs. Apply the selector to that equality. This is exactly compatibility.
-/

theorem logiOverlap (s : logiSelect) (P : Prop) :
    ∃ a b, logiCompatible P a b := by
  obtain ⟨pick, ok⟩ := s
  let l : logiSubset := ⟨logiLeft P, false, .inl rfl⟩
  let r : logiSubset := ⟨logiRight P, true, .inl rfl⟩
  refine ⟨pick l,pick r,ok l,ok r,?_⟩
  intro e
  exact congrArg pick (show l = r from Subtype.ext e)

/-!
**Theorem 58.7 · Diaconescu’s implication.** The set-level choice principle logiChoice implies excluded middle for every proposition.

**Proof.** Use Proposition 58.5 to obtain selection from inhabited Boolean subsets. By Lemma 58.6 there merely exists a compatible pair for any given P. The forward implication of Exercise 58.4 now gives the disjunction. The output is itself a proposition throughout the elimination of the choice assertions.
-/

theorem logiDiaconescu (ac : logiChoice) (P : Prop) : P ∨ ¬ P := by
  exact (logiPairIff P).mp (logiOverlap (logiSubsetChoice ac) P)

/-!
**Exercise 58.8 · A split map with surprising strength.** Consider the projection from pairs consisting of an inhabited Boolean subset and one of its members to the subset itself. Show that it is surjective. Prove directly that its having a right inverse implies excluded middle, without using the general choice principle.

**Solution.** For surjectivity take the witness from the inhabitation assertion and pair it with its index. For a right inverse, project its output to the chosen Boolean. The membership certificate initially refers to the index returned by the right inverse. Rewrite that index by the splitting equation to obtain membership at the required index. We have constructed the selector needed for Lemma 58.6, and Exercise 58.4 finishes the argument.
-/

theorem logiSingleMap :
    let B := fun S : logiSubset => {b : Bool // S.val b}
    (∀ S, ∃ x : Sigma B, x.1 = S) ∧
    ((∃ s : logiSubset → Sigma B, ∀ S, (s S).1 = S) →
      ∀ P : Prop, P ∨ ¬ P) := by
  intro B
  constructor
  · intro S
    obtain ⟨b,h⟩ := S.property
    exact ⟨⟨S,⟨b,h⟩⟩,rfl⟩
  · rintro ⟨s, h⟩ P
    have selector : logiSelect := by
      refine ⟨fun S => (s S).2.val, ?_⟩
      intro S
      have e := congrArg Subtype.val (h S)
      exact Eq.mp (congrFun e (s S).2.val) (s S).2.property
    exact (logiPairIff P).mp (logiOverlap selector P)

/-!
**Exercise 58.9 · When a direct algorithm is legitimate.** Suppose a decision is supplied for membership of false in every inhabited Boolean subset. Construct a selector and explain why this does not prove an unconditional version of Proposition 58.5.

**Solution.** Test membership of false. On success return false. On failure return true. The proof of membership in the latter case can open the asserted witness in the subset. If that witness were false it would contradict the test. If true it is exactly the proof required. The membership decision was extra input and it can already test arbitrary P by considering the right subset, whose membership at false is equivalent to P.
-/

theorem logiWithTest (d : ∀ S : logiSubset, Decidable (S.val false)) :
    logiSelect ∧ ∀ P : Prop, logiRight P false ↔ P := by
  constructor
  · refine ⟨fun S => @ite Bool (S.val false) (d S) false true, ?_⟩
    intro S
    change S.val (@ite Bool (S.val false) (d S) false true)
    split
    next p => exact p
    next np =>
      obtain ⟨b,hb⟩ := S.property
      cases b
      · exact False.elim (np hb)
      · exact hb
  · intro P
    exact ⟨fun h => h.resolve_left (by decide), fun p => .inr p⟩

/-!
In the higher interpretation the disjunction here is a mere assertion. For a mere proposition P the sum of P and its negation is itself a mere proposition. In each summand two answers agree, and opposing summands give a contradiction. Hence a truncated disjunction can also supply the decision in that setting. In Lean one must still respect the distinction between the sort Prop and a decision in Type from Chapter 56. This is why the checked implication above advertises precisely its logical conclusion.
-/

/-!
# 59. From a family to a map and back

A museum has a collection of slides indexed by specimens. One archivist stores one box of slides for each specimen. Another keeps all the slides together, each with a pointer to the specimen it came from. A request to reorganize the archive seems harmless until we ask what it means to recover the original collection. Should a pointer to a specimen be retained when we sort by specimen? Can a slide be duplicated during sorting? Which renamings should count as the same archive?

## The object classifier problem

Fix a base B. The first description is a family F of types indexed by B. The second is a type E and a projection from E to B, often called an object over B. A morphism over B from E to D is a function between their total types that preserves the projection. In the category of sets these objects and morphisms form the slice over B. Functions preserving the projection compose because the projection of the final output equals that of the intermediate output and hence that of the original input.

In this chapter B and the fibers are ordinary Lean types at a common universe level. Small will mean belonging to that level. The collection of all small families or of all small objects over B may live one level higher. Our goal is a classification in which we can recover both the objects and the allowable ways of transforming them. Later we ask what kind of identity turns that classification into an equality principle.

Assembly forms the dependent sum of all the fibers with projection to the first coordinate. Sorting a projection takes the fiber over b, consisting of an element of the total type with a certificate that its projection equals b. We use the definition of Fiber from Chapter 5.
-/

universe cu
variable {B J K : Type cu}

structure ClsOver (B : Type cu) where
  dom : Type cu
  pr : dom → B

def clsPack (F : B → Type cu) : ClsOver B :=
  ⟨Sigma F, Sigma.fst⟩

def clsSort (E : ClsOver B) (b : B) := Fiber E.pr b

structure ClsMap (E D : ClsOver B) where
  act : E.dom → D.dom
  over : ∀ e, D.pr (act e) = E.pr e

/-!
## Removing a redundant index

An element in the fiber of the assembly over b consists of an index a, an element u of F at a and a proof that a equals b. The proof permits us to move u to the requested fiber. Moving it backwards again needs some care because the index may have changed. We will compare the entire record after transport.

**Theorem 59.1 · Sort after assembly.** For every family F and index b, the fiber of its assembly over b is isomorphic to F at b. Its forward function transports the second coordinate along the supplied certificate.

**Proof.** As inverse give the input the index b and the reflexive certificate. This inverse followed by the forward function returns the input because transport along reflexivity computes. In the opposite direction unpack the indexed element and induct on its certificate, allowing the endpoint to vary. The reconstructed pair is then the original pair and the certificates coincide. Both functions use the given index without searching the rest of the base.
-/

theorem clsSortPack (F : B → Type cu) (b : B) :
    ∃ e : Iso (clsSort (clsPack F) b) (F b),
      ∀ x, e.go x = move F x.property x.val.2 := by
  refine ⟨⟨fun x => move F x.property x.val.2,
    fun u => ⟨⟨b,u⟩,rfl⟩, ?_, fun _ => rfl⟩, fun _ => rfl⟩
  rintro ⟨⟨a,u⟩,h⟩
  change a = b at h
  cases h
  rfl

/-!
An isomorphism over B consists of an isomorphism of the total types whose forward map preserves projections. We can recover the property for the backward map. This allows us to keep one equation as the defining requirement.
-/

structure ClsIso (E D : ClsOver B) where
  maps : Iso E.dom D.dom
  over : ∀ x, D.pr (maps.go x) = E.pr x

variable {P Q R : ClsOver B}

/-!
**Lemma 59.2 · The inverse stays over the base.** For any isomorphism over B, the backward map preserves projections too.

**Proof.** Apply the given forward equation to the backward image of y. The composite returns y by the right inverse law. Reverse the equation to obtain the required order of projections.
-/

theorem clsBackOver (e : ClsIso P Q) (y : Q.dom) :
    P.pr (e.maps.back y) = Q.pr y := by
  exact (e.over _).symm.trans (congrArg Q.pr (e.maps.right y))

/-!
**Theorem 59.3 · Assemble after sorting.** The assembly of the fibers of an object E over B is isomorphic over B to E. The forward map forgets both the requested index and the certificate.

**Proof.** Given an element of E, supply its actual projection as index and reflexivity as certificate. Forgetting them returns the element. In the other direction we begin with a specified index and certificate. Equality induction on the certificate identifies the index with the actual projection and reduces the reconstructed pair to the original. Preservation of the projection is the original certificate.
-/

theorem clsPackSort (E : ClsOver B) :
    ∃ e : ClsIso (clsPack (clsSort E)) E,
      ∀ b (x : clsSort E b), e.maps.go ⟨b,x⟩ = x.val := by
  refine ⟨⟨⟨fun x => x.2.val, fun y => ⟨E.pr y,⟨y,rfl⟩⟩,
    ?_, fun _ => rfl⟩, fun x => x.2.property⟩, fun _ _ => rfl⟩
  rintro ⟨b,⟨y,h⟩⟩
  cases h
  rfl

/-!
## What happens to arrows?

An inventory may have errors. A correction might send two records to the same slide, or omit a slide altogether. A useful classification should handle such functions as well as bijections. The only constraint imposed on a correction here is that it respects the specimen. Fiber by fiber we therefore allow arbitrary functions.

**Exercise 59.4 · Equality over a base.** Prove that two morphisms over B agree whenever their functions agree on every input.

**Solution.** Function extensionality identifies the fields that act on elements. After substitution both preservation fields prove the same proposition. Proof irrelevance in Lean identifies them. This argument uses the fact that equality in our base is proposition-valued.
-/

theorem clsMapExt (f g : ClsMap P Q) (h : ∀ x, f.act x = g.act x) :
    f = g := by
  have k := funext h
  cases f
  cases g
  cases k
  rfl

/-!
A family of functions gives a map between the assemblies by retaining the first coordinate and applying the corresponding function to the second. To go backwards apply a map of assemblies to a pair with the requested index. The resulting index need only agree with the requested one by an equality, so transport the output back along the map's preservation certificate.
-/

variable {F H M : B → Type cu}

def clsAssembleMap (f : ∀ b, F b → H b) :
    ClsMap (clsPack F) (clsPack H) where
  act x := ⟨x.1, f x.1 x.2⟩
  over _ := rfl

def clsReadMap (g : ClsMap (clsPack F) (clsPack H)) (b : B) (x : F b) :
    H b :=
  move H (g.over ⟨b,x⟩) (g.act ⟨b,x⟩).2

/-!
**Lemma 59.5 · Repairing an index.** Given a dependent pair with index a and a proof that a equals b, replacing the index by b and transporting the payload along that proof gives the original pair.

**Proof.** Induct on the proof, allowing b to vary. The replacement index is now the old one and the moved payload reduces to the old payload. Equality of the entire pairs follows by reflexivity.
-/

theorem clsRepair (F : B → Type cu) (x : Sigma F) (b : B) (h : x.1 = b) :
    Sigma.mk b (move F h x.2) = x := by
  cases h
  rfl

/-!
**Theorem 59.6 · Full faithfulness on maps.** Assembly induces an isomorphism from the type of fiberwise functions between two families to the type of maps between their assemblies over B.

**Proof.** Read a map back by repairing its output index. For an assembled function the certificate is reflexive, so reading returns the original function at every input. For a map supplied in advance, assembling its reading repairs each output pair. The lemma shows this pair equals the old one. Apply extensionality of maps over B.
-/

theorem clsMapEquiv (F H : B → Type cu) :
    ∃ e : Iso (∀ b, F b → H b) (ClsMap (clsPack F) (clsPack H)),
      e.go = clsAssembleMap := by
  refine ⟨⟨clsAssembleMap, clsReadMap, ?_, ?_⟩, rfl⟩
  · intro f
    funext b x
    rfl
  · intro g
    apply clsMapExt
    intro x
    exact clsRepair H (g.act x) x.1 (g.over x)

/-!
**Exercise 59.7 · Two corrections.** Suppose corrections f and g are performed successively in each fiber. Compare the assembly of their composite with successively applying their assemblies.

**Solution.** On the pair with index b and payload x both procedures retain b and produce g at b applied to f at b of x. This holds by the computation rules of assembly. The same inspection shows that the assembly of fiberwise identities is the identity.
-/

theorem clsComposeMaps (f : ∀ b, F b → H b) (g : ∀ b, H b → M b)
    (x : Sigma F) :
    (clsAssembleMap (F := F) (H := M) (fun b u => g b (f b u))).act x =
    (clsAssembleMap g).act ((clsAssembleMap f).act x) := by
  rfl

/-!
## Reading the result

In categorical terms assembly is a fully faithful functor and every object over B is isomorphic to an assembled one. Its essential surjectivity came with a concrete construction. No decision procedure for equality in B was required. A fiber is formed by asking for an equality certificate along with an element. Computing which of finitely many records to return from a physical archive would be a separate algorithmic problem.
-/

/-!
# 60. Changing the base by pullback

A second curator arranges a visiting exhibition. Its catalogue J has a map f to the original specimens B. It can request a specimen several times or never. How should a collection over B be transferred to the visiting catalogue? A family answers by substitution. At entry j put the collection over f of j. For a projection, this substitution will have a useful universal property.

## The square

Let E be an object over B. Over j take an element e of E together with a certificate that its projection is f of j. The new total type has two maps, one to J and one to the original total type. Following either map by its indicated projection into B gives the same result. A pair of maps from a test type K into J and E satisfying this equation is called a cone over the two maps into B.

We call a commuting square a pullback when every such cone comes from a unique map into the upper corner. We will prove the stronger explicit statement that functions from K to our new total type correspond bijectively to these cones. The comparison in this bijection must be composition with the two specified projections.
-/

def clsPull (E : ClsOver B) (f : J → B) : ClsOver J :=
  clsPack (fun j => clsSort E (f j))

def clsTop (E : ClsOver B) (f : J → B) (x : (clsPull E f).dom) :
    E.dom := x.2.val

structure ClsCone (E : ClsOver B) (f : J → B) (K : Type cu) where
  index : K → J
  point : K → E.dom
  square : ∀ k, E.pr (point k) = f (index k)

/-!
**Lemma 60.1 · The square commutes.** Projecting the original point of an element of the new total type gives the same result as applying f to its new index.

**Proof.** The second coordinate of the element belongs to the fiber over f of its new index. The defining certificate of this membership is exactly the asserted equality.
-/

theorem clsSquare (E : ClsOver B) (f : J → B) (x : (clsPull E f).dom) :
    E.pr (clsTop E f x) = f ((clsPull E f).pr x) := by
  exact x.2.property

/-!
**Exercise 60.2 · Two projections determine a point.** Prove that an element in this square is determined by its two projections to J and E.

**Solution.** Unpack both elements. Identify their indices using the first equality. Their second coordinates now lie in the same subtype of the original total type. The second equality identifies their underlying points, so subtype extensionality and congruence of pairing finish. In an intensional base the two witnesses of commutativity might carry different information, which would invalidate this last simplification.
-/

theorem clsPullPoint (E : ClsOver B) (f : J → B)
    (x y : (clsPull E f).dom)
    (h : (clsPull E f).pr x = (clsPull E f).pr y)
    (k : clsTop E f x = clsTop E f y) : x = y := by
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  change a = b at h
  cases h
  exact congrArg (Sigma.mk a) (Subtype.ext k)

/-!
## Factoring a cone

Given a cone, the value of its mediating map at k must have the prescribed index and point. Its square equation supplies just the certificate needed to form that value. Conversely a function into the proposed pullback gives a cone by applying the projections and the preceding commutativity lemma.
-/

def clsLift {E : ClsOver B} {f : J → B} (s : ClsCone E f K)
    (k : K) : (clsPull E f).dom :=
  ⟨s.index k, ⟨s.point k, s.square k⟩⟩

def clsProject (E : ClsOver B) (f : J → B)
    (t : K → (clsPull E f).dom) : ClsCone E f K where
  index k := (clsPull E f).pr (t k)
  point k := clsTop E f (t k)
  square k := clsSquare E f (t k)

/-!
**Theorem 60.3 · The pullback universal property.** For every test type K the projection of functions into the square is an isomorphism onto the type of cones.

**Proof.** Use the mediating map as inverse. Projecting a function and then reconstructing it returns each of its values by Exercise 60.2 because the two projections agree by computation. In the other order both functions of the cone are returned exactly. Unpacking the cone shows that the resulting record agrees with it.
-/

theorem clsPullback (E : ClsOver B) (f : J → B) (K : Type cu) :
    ∃ e : Iso (K → (clsPull E f).dom) (ClsCone E f K),
      e.go = clsProject E f := by
  refine ⟨⟨clsProject E f, clsLift, ?_, ?_⟩, rfl⟩
  · intro t
    funext k
    exact clsPullPoint E f _ _ rfl rfl
  · intro s
    cases s
    rfl

/-!
**Exercise 60.4 · Uniqueness with explicit equations.** Let t be any proposed mediating function for a cone s. Assume both projected functions agree pointwise with its legs. Show t is the canonical mediating function.

**Solution.** At each k the two projection equations compare t of k with the canonical value, since the latter has exactly the prescribed projections. Apply Exercise 60.2 and then function extensionality. This proof never chooses a point of K.
-/

theorem clsLiftUnique (E : ClsOver B) (f : J → B) (s : ClsCone E f K)
    (t : K → (clsPull E f).dom)
    (h : ∀ k, (clsPull E f).pr (t k) = s.index k)
    (d : ∀ k, clsTop E f (t k) = s.point k) : t = clsLift s := by
  funext k
  exact clsPullPoint E f _ _ (h k) (d k)

/-!
## Reindexing twice

The visiting exhibition may itself be sampled by a catalogue K with a map g to J. The two-step pullback remembers an intermediate index j and an equation that j equals g of k. The one-step pullback has discarded these. This explains why one expects a specified isomorphism between the two results. Literal identity of the chosen records would be an unnecessarily strong requirement.

**Lemma 60.5 · The original fiber reappears.** In the pullback of E along f, the fiber over j is isomorphic to the fiber of E over f of j.

**Proof.** By definition the pullback is the assembly of the original fibers indexed by f. Apply Theorem 59.1 at j. The comparison transports the second coordinate in the family of original fibers along the stored equality of new indices.
-/

theorem clsPullFiber (E : ClsOver B) (f : J → B) (j : J) :
    ∃ e : Iso (clsSort (clsPull E f) j) (clsSort E (f j)),
      ∀ x, e.go x =
        move (fun t => clsSort E (f t)) x.property x.val.2 := by
  exact clsSortPack (fun t => clsSort E (f t)) j

/-!
**Theorem 60.6 · Composition of base changes.** The pullback first along f and then along g is isomorphic over K to the pullback along their composite. The comparison preserves the original point of E as well.

**Proof.** An element on the two-step side has outer index k, intermediate index j, point e, the certificate for e over f of j and an equality from j to g of k. Keep k and e. Compose the first certificate with the image of the last equality under f. In the opposite direction insert g of k as the intermediate index with reflexivity. After substitution along the recorded equality, the two-step round trip returns the original data. The one-step round trip leaves both projections fixed, so it too returns its input.
-/

theorem clsPaste (E : ClsOver B) (f : J → B) (g : K → J) :
    ∃ e : ClsIso (clsPull (clsPull E f) g) (clsPull E (f ∘ g)),
      ∀ x, clsTop E (f ∘ g) (e.maps.go x) =
        clsTop E f (clsTop (clsPull E f) g x) := by
  let p : (clsPull (clsPull E f) g).dom → (clsPull E (f ∘ g)).dom :=
    fun x => ⟨x.1, ⟨x.2.val.2.val,
      x.2.val.2.property.trans (congrArg f x.2.property)⟩⟩
  let q : (clsPull E (f ∘ g)).dom → (clsPull (clsPull E f) g).dom :=
    fun x => ⟨x.1, ⟨⟨g x.1,x.2⟩,rfl⟩⟩
  refine ⟨⟨⟨p,q,?_,?_⟩, fun _ => rfl⟩, fun _ => rfl⟩
  · rintro ⟨k,⟨⟨j,x⟩,h⟩⟩
    change j = g k at h
    subst j
    rfl
  · intro x
    exact clsPullPoint E (f ∘ g) _ _ rfl rfl

/-!
**Exercise 60.7 · Pulling back along the identity.** Produce the unit comparison over B and identify its forward map.

**Solution.** Substituting the identity leaves the original family of fibers as the indexing family. Its assembly has the comparison of Theorem 59.3 to E. On each pair the comparison simply forgets the index and the certificate, so the forward map is the top projection of the square.
-/

theorem clsPullId (E : ClsOver B) :
    ∃ e : ClsIso (clsPull E id) E, e.maps.go = clsTop E id := by
  obtain ⟨e,h⟩ := clsPackSort E
  refine ⟨e,?_⟩
  funext x
  exact h x.1 x.2

/-!
## A check on coherence

There are two ways to simplify a sequence of three base changes, using the composition comparison at adjacent stages. At an input each method keeps the outermost index and original point and erases the two intermediate indices. Any choice of witnesses introduced during this erasure yields the same point of the one-step pullback by Exercise 60.2. This verification relies on uniqueness of the square certificates. In higher settings the certificates must be kept and compared explicitly.
-/

/-!
# 61. The generic family of pointed sets

Where do all the families in Chapter 59 come from? There is a single projection from which we can obtain every small family by pullback. Its domain consists of a small set together with a chosen element. The projection forgets the element. A map into its base specifies a small set at every input. The square expressing this observation is simple enough to calculate with, and it reveals exactly where univalence enters a classifier theorem.

## One projection, two sizes

Let the universe of small sets be the Lean type of all types at level cu. The generic projection has total type the dependent sum over these types of their elements. Both its domain and codomain lie at the next universe level. For a small base B and a family F on B, assembly maps into this large total type by sending a pair consisting of b and x to the set F at b marked by x. The upper map does not retain b.

We must accommodate a mixed-size square. In particular the previous chapter used a single size for its two projections. Here we give the generic square its own cone type. The test type K remains small for this calculation. The pair of functions specifying a cone consists of an index in B and a marked small set for every test point, with an equation identifying the underlying set with the one assigned to the index.
-/

def ClsMarked := Sigma (fun T : Type cu => T)

def clsForget (s : ClsMarked.{cu}) : Type cu := s.1

def clsMark (F : B → Type cu) (x : Sigma F) : ClsMarked.{cu} :=
  ⟨F x.1,x.2⟩

structure ClsRequest (F : B → Type cu) (K : Type cu) where
  index : K → B
  mark : K → ClsMarked.{cu}
  matchSet : ∀ k, clsForget (mark k) = F (index k)

/-!
**Lemma 61.1 · The generic square.** Sending a pair to its marked set and forgetting the mark has the same effect as projecting its index and applying the family.

**Proof.** The first component of the marked set was defined to be the value of the family at that very index. Both routes therefore give definitionally the same result.
-/

theorem clsGenericSquare (F : B → Type cu) (x : Sigma F) :
    clsForget (clsMark F x) = F ((clsPack F).pr x) := by
  rfl

/-!
To solve a request, use the supplied equality of small sets to carry the mark from the displayed set to the requested one. This uses native equality between types in an entirely legitimate direction. We are given the equality. We make no attempt to recover an equality from an arbitrary bijection here.
-/

def clsFulfill {F : B → Type cu} (s : ClsRequest F K) (k : K) : Sigma F :=
  ⟨s.index k, carry (s.matchSet k) (s.mark k).2⟩

def clsRequest (F : B → Type cu) (t : K → Sigma F) : ClsRequest F K where
  index k := (t k).1
  mark k := clsMark F (t k)
  matchSet k := clsGenericSquare F (t k)

/-!
**Lemma 61.2 · Changing the displayed set.** If the underlying set of a marked set s is equal to T, displaying T with the transported mark gives s again.

**Proof.** Induct on the equality with T variable. The transported mark is the original mark by computation of carry at reflexivity. Reassembly of the two original coordinates returns the original pair.
-/

theorem clsDisplay (s : ClsMarked.{cu}) (T : Type cu) (h : clsForget s = T) :
    (⟨T,carry h s.2⟩ : ClsMarked.{cu}) = s := by
  cases h
  rfl

/-!
**Exercise 61.3 · A request is determined by two functions.** Show that two requests agree if their indices and marked sets agree pointwise.

**Solution.** Apply function extensionality to each component. The remaining fields certify the same equality at every test point. Their types are propositions, so proof irrelevance gives equality of the full records. This is specific to native equality in the universe used here.
-/

theorem clsRequestExt (s t : ClsRequest F K)
    (h : ∀ k, s.index k = t.index k) (d : ∀ k, s.mark k = t.mark k) :
    s = t := by
  have p := funext h
  have q := funext d
  cases s
  cases t
  cases p
  cases q
  rfl

/-!
The request type mentions arbitrary small sets and lies one level higher than the functions into the assembly. To use our isomorphism record, which requires equal universe levels, we place the latter functions in ULift. Its operations up and down package and recover a function unchanged.

**Theorem 61.4 · Pulling back the generic projection.** For every family F and small test type K, the canonical map sending functions into the assembly to requests is an isomorphism.

**Proof.** Take fulfillment as the inverse. For a function into the assembly the requested identification is reflexive, so the output index and element are unchanged by fulfillment. In the other direction each index is recovered immediately. At each mark we have changed the displayed set along the matching certificate. Lemma 61.2 recovers the original marked set. Apply Exercise 61.3.
-/

theorem clsGenericPull (F : B → Type cu) (K : Type cu) :
    ∃ e : Iso (ULift.{cu+1} (K → Sigma F)) (ClsRequest F K),
      ∀ t, e.go t = clsRequest F t.down := by
  refine ⟨⟨fun t => clsRequest F t.down, fun s => ⟨clsFulfill s⟩,
    ?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨t⟩
    rfl
  · intro s
    exact clsRequestExt _ _ (fun _ => rfl)
      (fun k => clsDisplay (s.mark k) _ (s.matchSet k))

/-!
## Classification up to a specified isomorphism

The generic projection classifies each object E over B by the map that takes b to the fiber of E there. The previous result provides the pullback of the projection along that map. Theorem 59.3 identifies the pullback with E over B. No appeal to univalence has yet been made. The precise claim in this calculation is that every E has a specified presentation by such a pullback up to isomorphism.

**Exercise 61.5 · What is the classifying square of a given object?** For an object E over B exhibit a classifying function and an isomorphism over B from its assembly to E. Show that the fiber at any b in this proposed function really is the type of points of E with projection b.

**Solution.** Use sorting as the classifying function. At b this is by definition the subtype of points of E projecting to b. Theorem 59.3 supplies the comparison with E. The isomorphism forgets the redundant index, while its inverse recovers the index from the given projection.
-/

theorem clsClassify (E : ClsOver B) :
    ∃ F : B → Type cu, Nonempty (ClsIso (clsPack F) E) ∧
      ∀ b, F b = Fiber E.pr b := by
  obtain ⟨e,_⟩ := clsPackSort E
  exact ⟨clsSort E, ⟨e⟩, fun _ => rfl⟩

/-!
## The obstruction returns

A genuinely univalent classifier requires more. The comparison from paths between classifying functions to isomorphisms over B must itself be invertible in the set-valued interpretation. Consider a family with two elements over a one-point base. It has a nontrivial automorphism over the base. Can a native equality from the classifying function to itself induce that automorphism?

Transport along an equality of families at the level of total types uses the equality of dependent sums obtained by applying the dependent sum operator. The operation below records that particular transport. A separate definition exchanges the two labels above the unique base point and leaves its index alone.
-/

def clsAlong {F H : B → Type cu} (p : F = H) : Sigma F → Sigma H :=
  carry (congrArg Sigma p)

def clsBits (_ : Unit) := Bool

def clsExchange : ClsIso (clsPack clsBits) (clsPack clsBits) where
  maps := ⟨fun x => ⟨x.1,!x.2⟩, fun x => ⟨x.1,!x.2⟩,
    by rintro ⟨i,b⟩; cases b <;> rfl, by rintro ⟨i,b⟩; cases b <;> rfl⟩
  over _ := rfl

/-!
**Counterexample 61.6 · Genericity without univalence.** No native loop of the two-element family over Unit induces the exchange of its two labels.

**Proof.** Lemma 2.2 gives the identity function for transport around any native loop of its dependent sum. Agreement with exchange would identify the pair marked false with the pair marked true. Project the second coordinate, here in the constant Boolean fiber, to contradict distinctness of the two constructors.
-/

theorem clsNativeGap (p : clsBits = clsBits) :
    clsAlong p ≠ clsExchange.maps.go := by
  unfold clsAlong
  rw [forget]
  intro h
  have k : false = true := congrArg (fun x : Sigma clsBits => x.2)
    (congrFun h ⟨(),false⟩)
  cases k

/-!
## A second interpretation of the square

In intensional type theory a cone over the generic projection contains an identification between small types. We may use the same transport recipe to solve it. The inverse calculation must retain the identification as part of the data. At an individual test point it reduces to the following statement. For a fixed type T, a triple consisting of a type S, a point in S and a path from S to T is equivalent to a point in T. Transport gives the forward function, and displaying T with reflexivity gives the reverse. For the composite on triples induct on the path with S varying. At reflexivity the path coordinate as well as the other two coordinates is returned unchanged. Function extensionality applies the argument pointwise to requests. This computation is the homotopy pullback version of the square. It avoids discarding the path coordinate by proof irrelevance.

When the universe is univalent its paths also encode equivalences. The remaining question is whether a family of such equivalences captures exactly the isomorphisms of assemblies over B. We will calculate this comparison in the groupoid setting of Chapter 23.
-/

/-!
# 62. What the classifier remembers

Suppose two catalogues of fibers F and H have been assembled over B. We are given a bijection of their total collections preserving each specimen pointer. Does this determine a unique path between the family codes? The answer depends on which paths the universe provides. A groupoid calculation can make the entire comparison visible, from the action on one slide to the inverse laws of the classifier.

## Reading an isomorphism one fiber at a time

Continue to use a small set as the base, regarded as discrete. A code is a function assigning a small set to each b. Use the groupoid of small sets of Chapter 23 at each b independently. A path from F to H thus consists of an isomorphism from F at b to H at b for every b. No naturality condition along distinct base points is needed because in a discrete base there are no arrows between distinct objects.

Identity, composition and inversion are all computed pointwise. The groupoid laws follow by function extensionality from the corresponding isomorphism laws at each point. A path acts on the assembly by keeping the index and applying the selected fiber isomorphism. Applying its pointwise inverse gives the inverse action, by the two inverse laws in the chosen fiber.
-/

def clsCodes (B : Type cu) : GrpBase.{cu,cu+1} (B → Type cu) where
  Hom F H := ∀ b, Iso (F b) (H b)
  unit F b := grpId (F b)
  seq p q b := grpSeq (p b) (q b)
  inv p b := grpInv (p b)
  start p := funext (fun b => (grpIsoLaws (p b) (grpId _) (grpId _)).1)
  finish p := funext (fun b => (grpIsoLaws (p b) (grpId _) (grpId _)).2.1)
  assoc p q r := funext (fun b => (grpIsoLaws (p b) (q b) (r b)).2.2)
  outBack p := funext (fun b => (grpIsoReturns (p b)).1)
  backOut p := funext (fun b => (grpIsoReturns (p b)).2)

def clsPathAct (p : ∀ b, Iso (F b) (H b)) :
    ClsIso (clsPack F) (clsPack H) where
  maps := ⟨fun x => ⟨x.1,(p x.1).go x.2⟩, fun x => ⟨x.1,(p x.1).back x.2⟩,
    fun x => congrArg (Sigma.mk x.1) ((p x.1).left x.2),
    fun x => congrArg (Sigma.mk x.1) ((p x.1).right x.2)⟩
  over _ := rfl

/-!
**Lemma 62.1 · Determine an isomorphism over B.** Two isomorphisms over B agree if their forward maps on total types agree at each point.

**Proof.** Apply Lemma 22.5 to identify their underlying isomorphisms. The projection equations are proofs of a proposition, so once the isomorphisms agree the records agree.
-/

theorem clsIsoExt (e d : ClsIso P Q) (h : ∀ x, e.maps.go x = d.maps.go x) :
    e = d := by
  have k := grpIsoExt e.maps d.maps h
  cases e
  cases d
  cases k
  rfl

/-!
**Exercise 62.2 · Detect a fiber element.** If two pairs have the same specified index b and are equal, show that their payloads agree.

**Solution.** Injectivity of dependent pairing gives heterogeneous equality of payloads since the general rule must also handle different indices. Here their types are already the same. Convert the heterogeneous equality to ordinary equality. In a higher base an equality of pairs can travel along a nontrivial loop of indices. The analogous inference would require control of that loop.
-/

theorem clsPayload (F : B → Type cu) (b : B) (x y : F b)
    (h : Sigma.mk b x = Sigma.mk b y) : x = y := by
  exact eq_of_heq (Sigma.mk.inj h).2

/-!
Let e be an isomorphism between two assemblies over B. Its forward map and its backward map both preserve projection by Lemma 59.2. Read these maps as fiberwise functions using Chapter 59. The important equation is that pairing a recovered payload with its requested index returns exactly the original output pair.
-/

def clsForward (e : ClsIso (clsPack F) (clsPack H)) :
    ∀ b, F b → H b :=
  clsReadMap ⟨e.maps.go,e.over⟩

def clsReverse (e : ClsIso (clsPack F) (clsPack H)) :
    ∀ b, H b → F b :=
  clsReadMap ⟨e.maps.back,clsBackOver e⟩

/-!
**Lemma 62.3 · Recover the output pair.** At a fixed b the pair formed from b and the forward reading of x is the forward image of the pair formed from b and x. The reverse reading has the corresponding property.

**Proof.** Apply the repair lemma of Chapter 59 to each output. The forward certificate is the projection law of e. The reverse one is its consequence for the backward map. This gives both equalities of whole pairs without comparing elements in different fibers.
-/

theorem clsRecoverPair (e : ClsIso (clsPack F) (clsPack H)) (b : B) :
    (∀ x, Sigma.mk b (clsForward e b x) = e.maps.go ⟨b,x⟩) ∧
    (∀ y, Sigma.mk b (clsReverse e b y) = e.maps.back ⟨b,y⟩) := by
  exact ⟨fun x => clsRepair H _ b (e.over ⟨b,x⟩),
    fun y => clsRepair F _ b (clsBackOver e ⟨b,y⟩)⟩

/-!
**Proposition 62.4 · The recovered functions are inverse.** At every b, the reverse reading undoes the forward reading and the forward reading undoes the reverse reading.

**Proof.** To compare payloads first pair both with b. In the first composite, recover the outer pair as a backward image, then replace its input pair by the forward image from the previous lemma. The left inverse law on total types now applies. In the opposite order the outer image is forward and the inner image backward. Apply the right inverse law. Finally use Exercise 62.2 to recover the two payload equations.
-/

theorem clsRecoverInv (e : ClsIso (clsPack F) (clsPack H)) (b : B) :
    (∀ x, clsReverse e b (clsForward e b x) = x) ∧
    (∀ y, clsForward e b (clsReverse e b y) = y) := by
  obtain ⟨p,q⟩ := clsRecoverPair e b
  constructor
  · intro x
    apply clsPayload F b
    rw [q,p]
    exact e.maps.left _
  · intro y
    apply clsPayload H b
    rw [p,q]
    exact e.maps.right _

/-!
We can now define a path of codes from the recovered fiberwise isomorphisms. The construction is uniform in the input isomorphism over B. It takes no chosen representatives and uses no global choice.
-/

def clsReadPath (e : ClsIso (clsPack F) (clsPack H)) (b : B) :
    Iso (F b) (H b) :=
  ⟨clsForward e b, clsReverse e b,
    (clsRecoverInv e b).1, (clsRecoverInv e b).2⟩

/-!
## The canonical comparison

**Theorem 62.5 · Paths classify isomorphisms over the base.** For any F and H over a discrete small base, the canonical action of paths of codes on their assemblies is an isomorphism from the arrow set between the codes to the set of isomorphisms of assemblies over the base.

**Proof.** Send an isomorphism back to the path just constructed. On a given path, reading the assembled map recovers its forward function on every fiber by computation since the index has been kept literally. Extensionality of isomorphisms followed by function extensionality gives equality of paths. Starting instead with an isomorphism over B, the forward function of the reassembled path agrees with it at every pair by Lemma 62.3. Apply Lemma 62.1.
-/

theorem clsPathComparison (F H : B → Type cu) :
    ∃ d : Iso ((clsCodes B).Hom F H) (ClsIso (clsPack F) (clsPack H)),
      ∀ p, d.go p = clsPathAct (F := F) (H := H) p := by
  refine ⟨⟨clsPathAct, clsReadPath, ?_, ?_⟩, fun _ => rfl⟩
  · intro p
    funext b
    exact grpIsoExt _ _ (fun _ => rfl)
  · intro e
    apply clsIsoExt
    rintro ⟨b,x⟩
    exact (clsRecoverPair e b).1 x

/-!
**Exercise 62.6 · Compatibility with composition.** Prove that the action of two successive paths is the composite of their actions on the total types.

**Solution.** At the pair with coordinates b and x both procedures pair b with the forward image of x under the first isomorphism at b followed by the second. The definition of pointwise composition gives the claim by computation. Stationary paths likewise act as identity maps on all pairs.
-/

theorem clsPathCompose (p : ∀ b, Iso (F b) (H b))
    (q : ∀ b, Iso (H b) (M b)) (x : Sigma F) :
    (clsPathAct (F := F) (H := M) (fun b => grpSeq (p b) (q b))).maps.go x =
      (clsPathAct q).maps.go ((clsPathAct p).maps.go x) := by
  rfl

/-!
**Exercise 62.7 · Recover the missing exchange.** Exhibit a loop of codes over the one-point base that acts as the exchange of Chapter 61.

**Solution.** Use the swap at every base point. The assembled action keeps the index and negates the bit. The exchange has that very same forward function, so both isomorphisms over the base agree. This witnesses exactly what failed in Counterexample 61.6.
-/

theorem clsExchangeFound :
    ∃ p : (clsCodes Unit).Hom clsBits clsBits,
      clsPathAct (F := clsBits) (H := clsBits) p = clsExchange := by
  exact ⟨fun _ => grpSwap, clsIsoExt _ _ (fun _ => rfl)⟩

/-!
## What is represented?

For a fixed discrete B, take the groupoid with objects all small maps to B and arrows their isomorphisms over B. The operations on the underlying isomorphisms preserve projections. For composition this follows by two successive projection equations, and for inversion it follows from Lemma 59.2. The groupoid laws follow from the corresponding laws on the total types and Lemma 62.1. Assembly from the groupoid of codes is a functor by Exercise 62.6. It is fully faithful by Theorem 62.5 and essentially surjective by Theorem 59.3. In this sense the groupoid of small sets represents the assignment sending a discrete base to its groupoid of small maps.

Representability includes a compatibility in the base. Substitution of codes along f sends F to the family assigning F of f of j to j. On the side of maps the corresponding operation is pullback. An isomorphism comparing the two descriptions takes a pair with index j to the original pair indexed by f of j with its reflexive certificate. Conversely we repair the original pair along the given certificate. The next calculation gives that comparison over J.

**Theorem 62.8 · Substitution is pullback.** Assembly after substitution along f is isomorphic over J to pulling the assembly back along f. The top projection of this comparison sends a point at j to the same payload at f of j.

**Proof.** Use the forward map just described. For the reverse map keep j and transport the original payload along the index certificate. On the substitution side the composite returns the pair because the certificate is reflexive. On the pullback side compare the two projections by Exercise 60.2. The index is unchanged and the original point agrees by Lemma 59.5. Both the over condition and the asserted formula for the top projection hold by construction.
-/

theorem clsSubstitution (F : B → Type cu) (f : J → B) :
    ∃ e : ClsIso (clsPack (fun j => F (f j))) (clsPull (clsPack F) f),
      ∀ j x, clsTop (clsPack F) f (e.maps.go ⟨j,x⟩) = ⟨f j,x⟩ := by
  let p : Sigma (fun j => F (f j)) → (clsPull (clsPack F) f).dom :=
    fun x => ⟨x.1,⟨⟨f x.1,x.2⟩,rfl⟩⟩
  let q : (clsPull (clsPack F) f).dom → Sigma (fun j => F (f j)) :=
    fun x => ⟨x.1, move F x.2.property x.2.val.2⟩
  refine ⟨⟨⟨p,q,fun _ => rfl,?_⟩,fun _ => rfl⟩,fun _ _ => rfl⟩
  intro x
  exact clsPullPoint (clsPack F) f _ _ rfl
    (clsRepair F x.2.val (f x.1) x.2.property)

/-!
## The intensional reading

For comparison, work now in intensional type theory with function extensionality and a univalent universe containing a small base B and all total types under discussion. Consider the type of families of small types on B and the type of pairs consisting of a small type E and a map from E to B. Assembly and sorting are inverse equivalences between these two types. To see the first inverse law, the calculation of Theorem 59.1 works with paths, since induction on the certificate returns the full record including the path. Univalence turns the resulting fiber equivalences into paths of types and function extensionality identifies the families.

For the second inverse law the map from a reassembled total type to E that forgets the index and certificate is an equivalence. Its inverse inserts the actual index and reflexivity, and path induction on the certificate proves the composite on triples as in Theorem 59.3. The equivalence gives a path of total types by univalence. For transport of maps to B along this path, the domain changes by precomposition with the inverse equivalence. This follows by path induction for a general path and the computation law for univalence on the particular path. Here the inverse inserts exactly the given projection as index, so the resulting map to B is the original one by function extensionality. The path rule for dependent pairs combines these two coordinates. The two inverse laws exhibit an equivalence.

This argument explains the role of each assumption. The assembly and sorting operations require dependent sums and identity types. Computing their composites produces equivalences of underlying types. Univalence and function extensionality turn those computations into identities in the two types being classified. For arbitrary higher bases, square witnesses and the paths between them remain part of the data. The checked groupoid comparison above treats discrete bases and set fibers, where the simplifications in Exercises 60.2 and 62.2 are justified.
-/

/-!
# 63. Reflection and modal types

Suppose an observer may record only answers of certain kinds. If the only allowed answers are mere propositions, then an inhabited input type and the one-point type have the same effect on any allowed test. To specify a function from either of them to a proposition one needs that proposition to hold. What construction on the inputs retains precisely the information that the permitted tests can use?

Chapter 9 gave one answer. The support of a type is itself a mere proposition, and specifying a function from the support to any mere proposition is equivalent to specifying a function from the original type. We now treat this as an instance of reflection. The abstraction will let us distinguish two ways a map can be invisible to the observer, globally and in every fiber.

## What a reflector must provide

A subuniverse here is specified by a property of small types stable under isomorphism. Call the types having the property local. A reflector sends each X to a local type L X with a unit map from X to L X. Precomposing with the unit must identify maps from L X to any local Y with maps from X to Y. In sets this means that each map into Y extends uniquely along the unit. For higher types the full requirement is an equivalence of mapping spaces.

The following record supplies the extension operation itself. Its equation describes what happens on each input in the image of the unit. The uniqueness field states that this equation determines the extension among all candidates. Locality is recorded as a proposition. The final field makes invariance under changes of presentation explicit.
-/

structure modlReflector where
  localType : Type u → Prop
  obj : Type u → Type u
  eta : {X : Type u} → X → obj X
  closed : ∀ X, localType (obj X)
  extend : {X Y : Type u} → localType Y → (X → Y) → obj X → Y
  beta : ∀ {X Y} (h : localType Y) (f : X → Y) x,
    extend h f (eta x) = f x
  uniq : ∀ {X Y} (h : localType Y) (f : X → Y) (g : obj X → Y),
    (∀ x, g (eta x) = f x) → g = extend h f
  respect : ∀ {X Y}, Iso X Y → localType X → localType Y

/-!
**Theorem 63.1 · Testing by mapping types.** For any reflector L, domain X and local codomain Y, precomposition by the unit is an isomorphism from functions on L X with values in Y to functions on X with values in Y.

**Proof.** Use extension as the inverse. The extension of the restriction of g agrees with g because g itself has the prescribed restriction. For the other direction evaluate a restricted extension at each input. The unit equation gives the required value and extensionality proves equality.
-/

theorem modlMapping (L : modlReflector.{u}) (X Y : Type u)
    (h : L.localType Y) :
    ∃ e : Iso (L.obj X → Y) (X → Y), ∀ g, e.go g = g ∘ L.eta := by
  refine ⟨⟨fun g => g ∘ L.eta, L.extend h, ?_, ?_⟩, fun _ => rfl⟩
  · intro g
    exact (L.uniq h _ g (fun _ => rfl)).symm
  · intro f
    exact funext (L.beta h f)

/-!
**Lemma 63.2 · Agreement on generators.** Two maps from L X into a local type agreeing on every unit value are equal.

**Proof.** Use their common restriction as the input to extension. The uniqueness law identifies each map with this extension. Alternatively apply cancellation to the isomorphism of Theorem 63.1.
-/

theorem modlGenerators (L : modlReflector.{u}) (h : L.localType V)
    (f g : L.obj U → V) (eq : ∀ x, f (L.eta x) = g (L.eta x)) : f = g := by
  obtain ⟨e, he⟩ := modlMapping L U V h
  apply (strCancel e _ _).mp
  rw [he, he]
  exact funext eq

/-!
## The operation on maps

For a function f from U to V, first follow f with the unit at V. Its codomain L V is local, so this composite extends along the unit at U. Call the extension L f. We have defined the action on maps using only the action on objects and the universal property.
-/

def modlMap (L : modlReflector.{u}) (f : U → V) : L.obj U → L.obj V :=
  L.extend (L.closed V) (L.eta ∘ f)

/-!
**Proposition 63.3 · Naturality and composition.** Applying L f to the unit at x gives the unit at f x. Furthermore, reflection of a composite is the composite of the reflected maps.

**Proof.** The first assertion is the unit computation rule for extension. For the second, both maps land in L W, a local type. Test at a unit value by Lemma 63.2. The direct route gives the unit at g applied to f x. On the other route use the computation first for f and then for g. The answers coincide.
-/

theorem modlCompose (L : modlReflector.{u}) (f : U → V) (g : V → W) :
    (∀ x, modlMap L f (L.eta x) = L.eta (f x)) ∧
      modlMap L (g ∘ f) = modlMap L g ∘ modlMap L f := by
  refine ⟨L.beta _ _, ?_⟩
  apply modlGenerators L (L.closed W)
  intro x
  simp only [modlMap, Function.comp_apply, L.beta]

/-!
**Exercise 63.4 · Identity preservation.** Verify that reflection sends the identity of U to the identity of L U.

**Solution.** Test at the unit values. The reflected identity returns the unit at the unchanged input by naturality. The ordinary identity on the reflected type has exactly that effect, so Lemma 63.2 applies.
-/

theorem modlIdentity (L : modlReflector.{u}) (U : Type u) :
    modlMap L (@id U) = id := by
  apply modlGenerators L (L.closed U)
  exact fun x => L.beta _ _ x

/-!
**Theorem 63.5 · Recognition by the unit.** A type X is local exactly when its unit is the forward map of an isomorphism from X to L X.

**Proof.** If X is local, extend the identity on X to a return map from L X. The unit equation gives the left inverse law. For the right inverse law compare the unit after the return map with the identity of L X. They agree at each unit value by the left inverse law, so agree everywhere by Lemma 63.2. Conversely L X is local. Carry this property back across the reversed isomorphism by the invariance field.
-/

theorem modlRecognize (L : modlReflector.{u}) (X : Type u) :
    L.localType X ↔ ∃ e : Iso X (L.obj X), e.go = L.eta := by
  constructor
  · intro h
    let r := L.extend h (@id X)
    have a (x : X) : r (L.eta x) = x := L.beta h id x
    have b : L.eta ∘ r = id :=
      modlGenerators L (L.closed X) _ _ (fun x => congrArg L.eta (a x))
    exact ⟨⟨L.eta, r, a, fun y => congrFun b y⟩, rfl⟩
  · rintro ⟨e, _⟩
    exact L.respect (strRev e) (L.closed X)

/-!
In particular applying the unit to a reflected type gives an isomorphism. This is the idempotence expected of reflection. One further application has no new distinctions to remove.

## From reflection to a modality

For a reflective subuniverse to be a modality we require closure under dependent sums of local types over a local base. In univalent foundations this is one characterization of modalities. We use the closure condition explicitly. The support construction meets it. First package the reflector of Chapter 9. Its uniqueness field follows directly from thinness of the target, and locality transfers through any isomorphism by applying its forward map to equality of decoded elements.
-/

def modlSupport : modlReflector.{u} where
  localType X := depThin X
  obj := depSupport
  eta := depSeal
  closed := depAllSealed
  extend := fun h f => depDescend h f
  beta := fun _ _ _ => rfl
  uniq := fun h _ _ _ => funext (fun _ => h _ _)
  respect := fun e h a b => (e.right a).symm.trans
    ((congrArg e.go (h _ _)).trans (e.right b))

def modlSigmaClosed (L : modlReflector.{u}) : Prop :=
  ∀ {X : Type u} (B : X → Type u), L.localType X →
    (∀ x, L.localType (B x)) → L.localType (Sigma B)

/-!
**Exercise 63.6 · Dependent sums of local types.** Prove that the support reflector is closed under the stated dependent sums.

**Solution.** Two candidate pairs have equal first coordinates because the base is a mere proposition. After transporting the second coordinate along this equality, both second coordinates belong to one fiber, a mere proposition by hypothesis. Apply the dependent pair criterion from Chapter 6.
-/

theorem modlSupportClosure : modlSigmaClosed modlSupport.{u} := by
  intro X B h k a b
  apply (depPairCriterion B a b).mpr
  exact ⟨h a.1 b.1, k b.1 _ _⟩

/-!
**Example 63.7 · A one-step locality test.** A type U is local for support exactly when every map from Bool into U factors through the unique function from Bool to Unit.

**Proof.** If U is thin, use the value at false as a constant factor. Conversely any two points of U define a function on Bool. Factoring it through the same point of Unit identifies those two values. This also covers the case of empty U, where there is no function on Bool to test.
-/

theorem modlTwoPoint (U : Type u) :
    modlSupport.localType U ↔
      ∀ f : Bool → U, ∃ g : Unit → U, ∀ b, g () = f b := by
  constructor
  · intro h f
    exact ⟨fun _ => f false, fun b => h _ _⟩
  · intro h a b
    obtain ⟨g, hg⟩ := h (fun z => if z then b else a)
    exact (hg false).symm.trans (hg true)

/-!
# 64. Detecting a map by lifting problems

For the support modality a map with local fibers is an embedding. A map with fibers whose reflections are contractible is a cover. Indeed a reflected fiber is a mere proposition, so giving a center is sufficient to contract it. A certificate of surjectivity from Chapter 10 gives exactly such a center for every target.

We already know that every map factors as a cover followed by an embedding, and that a square with those vertical sides admits a unique diagonal. It is worth asking how much of the definitions could be recovered if only the lifting behavior were visible. Could a map failing to cover its target still solve every lifting problem against embeddings?

## Encoding a square

Let s go from U to V on the left and m from W to A on the right. The top edge f goes from U to W, and the bottom g from V to A. A diagonal d must satisfy two triangles. We say that s is left orthogonal to m, or equivalently m is right orthogonal to s, when every commutative square with these sides has exactly one diagonal. In a higher setting the type of coherent fillers must be contractible. For sets equality of the functions determines the filler.
-/

def modlOrth (s : U → V) (m : W → A) : Prop :=
  ∀ (f : U → W) (g : V → A), (∀ x, m (f x) = g (s x)) →
    ∃ d : V → W, d ∘ s = f ∧ m ∘ d = g ∧
      ∀ k, k ∘ s = f → m ∘ k = g → k = d

/-!
**Proposition 64.1 · Orthogonality of the factors.** If s has a cover certificate and m is an embedding, then s is left orthogonal to m.

**Proof.** Theorem 10.6 supplies a diagonal and its triangle equations. Given another diagonal, both agree after m since each composite is g. The second assertion of Exercise 10.7 forces equality. In this use of uniqueness we do not need the upper triangle.
-/

theorem modlLift (s : U → V) (m : W → A)
    (c : depCover s) (e : depEmbed m) : modlOrth s m := by
  intro f g h
  obtain ⟨d, a, b⟩ := depDiagonal s m f g c e h
  exact ⟨d, a, b, fun k _ hk => (depForced s m k d).2 e (hk.trans b.symm)⟩

/-!
**Lemma 64.2 · A single square detects coverage.** If s is left orthogonal to its own image inclusion, then it has a cover certificate.

**Proof.** Use the canonical map to the image as the upper edge and the identity of V as the lower edge. The square commutes by the formula for the image factorization. The diagonal assigns an image point to every y in V. The lower triangle says its first coordinate is y. Its second coordinate is a sealed preimage of that first coordinate. Transport along the triangle equation to obtain the required sealed preimage of y.
-/

theorem modlCoverTest (s : U → V)
    (h : modlOrth s (depInclude s)) : Nonempty (depCover s) := by
  obtain ⟨d, _, hd, _⟩ := h (depHit s) id (fun _ => rfl)
  refine ⟨fun y => ?_⟩
  have p : (d y).1 = y := congrFun hd y
  exact move (fun z => depSupport (Fiber s z)) p (d y).2

/-!
**Exercise 64.3 · The dual square.** Suppose the canonical map from W to the image of m is left orthogonal to m. Prove that m is an embedding.

**Solution.** Draw the square with this canonical map on the left, m on the right, identity on top and the image inclusion below. A diagonal gives a left inverse to the canonical map. If two inputs have the same image under m, their canonical image points agree since the image inclusion is an embedding. Apply the left inverse to recover equality of the inputs.
-/

theorem modlEmbeddingTest (m : W → A)
    (h : modlOrth (depHit m) m) : depEmbed m := by
  obtain ⟨d, hd, _, _⟩ := h id (depInclude m) (fun _ => rfl)
  apply (depCancellation m).mpr
  intro x y eq
  have p : depHit m x = depHit m y :=
    (depCancellation _).mp (depImageProjection m) _ _ eq
  exact (congrFun hd x).symm.trans ((congrArg d p).trans (congrFun hd y))

/-!
## The two orthogonal classes

The last two problems used only one test map for each input. That map was built using the input itself. We can now quantify over a class of tests that is fixed in advance.

**Theorem 64.4 · The left class.** A map s is a cover exactly when it is left orthogonal to all embeddings between small types.

**Proof.** From the existence of a cover certificate use Proposition 64.1 for each embedding. Conversely specialize to the image inclusion, which is an embedding by Lemma 10.4. Lemma 64.2 gives the certificate.
-/

theorem modlLeftClass (s : U → V) :
    Nonempty (depCover s) ↔
      ∀ {X Y : Type u} (m : X → Y), depEmbed m → modlOrth s m := by
  constructor
  · rintro ⟨c⟩ X Y m e
    exact modlLift s m c e
  · intro h
    exact modlCoverTest s (h _ (depImageProjection s))

/-!
**Theorem 64.5 · The right class.** A map m is an embedding exactly when every cover between small types is left orthogonal to m.

**Proof.** An embedding passes all these tests by Proposition 64.1. For the converse use the canonical map into the image of m. This is a cover by Theorem 10.5. The resulting lifting property is the hypothesis of Exercise 64.3.
-/

theorem modlRightClass (m : W → A) :
    depEmbed m ↔
      ∀ {X Y : Type u} (s : X → Y), depCover s → modlOrth s m := by
  constructor
  · intro e X Y s c
    exact modlLift s m c e
  · intro h
    obtain ⟨c⟩ := (depImageFactor m).1
    exact modlEmbeddingTest m (h _ c)

/-!
An orthogonal factorization system consists of two classes of maps determining one another by these lifting conditions and providing factorizations for all maps. Theorem 10.5 and Lemma 10.4 provide the factorizations. Theorems 64.4 and 64.5 complete the identification of the two classes. We next calculate what happens when one chooses another intermediate type.

## The intermediate object

Suppose s followed by m and t followed by n are two factorizations of the same function. Assume s and t are covers and m and n embeddings. The second factorization has a different middle object W. A comparison from V to W should take s to t and preserve the projections to A.

**Exercise 64.6 · The unique comparison.** Construct the comparison and show that every map commuting with the projection triangle equals it.

**Solution.** Apply Proposition 64.1 with s and n on the sides, t across the top and m along the bottom. Equality of the two composites is the square condition. The resulting diagonal gives the comparison. Any other map with the same projection after n agrees by cancellation of the embedding n.
-/

theorem modlCompare (s : U → V) (t : U → W) (m : V → A) (n : W → A)
    (c : depCover s) (e : depEmbed n) (eq : m ∘ s = n ∘ t) :
    ∃ d : V → W, d ∘ s = t ∧ n ∘ d = m ∧ ∀ k, n ∘ k = m → k = d := by
  obtain ⟨d, a, b, _⟩ := modlLift s n c e t m (congrFun eq.symm)
  exact ⟨d, a, b, fun k hk => (depForced s n k d).2 e (hk.trans b.symm)⟩

/-!
**Theorem 64.7 · Uniqueness of image factorizations.** Two cover and embedding factorizations of the same map admit an isomorphism of their intermediate types commuting with both triangles. Its forward map is uniquely determined by the projection triangle.

**Proof.** Obtain comparisons in both directions by Exercise 64.6. For a composite returning to V apply m. The projection equations first replace m after the reverse comparison by n, then n after the forward one by m. Cancel m to recover the starting point. Reverse the roles to prove the other inverse law. Uniqueness is exactly the uniqueness for the first comparison.
-/

theorem modlImageUnique (s : U → V) (t : U → W) (m : V → A) (n : W → A)
    (cs : depCover s) (ct : depCover t) (em : depEmbed m)
    (en : depEmbed n) (eq : m ∘ s = n ∘ t) :
    ∃ e : Iso V W, e.go ∘ s = t ∧ n ∘ e.go = m ∧
      ∀ k, n ∘ k = m → k = e.go := by
  obtain ⟨d, a, b, h⟩ := modlCompare s t m n cs en eq
  obtain ⟨r, _, l, _⟩ := modlCompare t s n m ct em eq.symm
  refine ⟨⟨d, r, ?_, ?_⟩, a, b, h⟩
  · exact fun x => (depCancellation m).mp em _ _
      ((congrFun l (d x)).trans (congrFun b x))
  · exact fun y => (depCancellation n).mp en _ _
      ((congrFun b (r y)).trans (congrFun l y))

/-!
# 65. Changing the base of an image

Suppose a family of readings is indexed by a set V. A new experiment selects a reading for each parameter w in W by a map g from W to V. We may first keep only the readings that can occur and then make the selection. Alternatively, we may first perform the experiment and then ask which parameters admit a reading. Is the resulting subobject of W the same?

This is a question about pulling an image back along a map. To answer it without identifying two differently presented types by fiat, we will construct the comparison isomorphism and check its projection to W.

## Pullback in fiber form

Let f go from U to V and g from W to V. Over w put the fiber of f at g w. Its total space is a pullback, with projections to U and W. A point consists of a parameter, a compatible input and evidence of compatibility. This is the set-level construction. For a homotopy pullback the evidence would be a path with its own comparisons.
-/

def modlPull (f : U → V) (g : W → V) :=
  Sigma (fun w => Fiber f (g w))

def modlFirst (f : U → V) (g : W → V) (p : modlPull f g) : U :=
  p.2.val

def modlBase (f : U → V) (g : W → V) (p : modlPull f g) : W :=
  p.1

/-!
**Lemma 65.1 · Two coordinates suffice.** Two points of the pullback with equal projections to U and W are equal.

**Proof.** Decompose each point into its parameter and fiber entry. First identify the parameters by the second projection equality, thereby putting both fiber entries into the same fiber. Their input coordinates are equal by the first projection equality. Subtype extensionality then identifies the entries. Apply the pairing function to this equality.
-/

theorem modlPullExt (f : U → V) (g : W → V) (p q : modlPull f g)
    (h : modlFirst f g p = modlFirst f g q)
    (k : modlBase f g p = modlBase f g q) : p = q := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  change x = y at k
  cases k
  exact congrArg (Sigma.mk x) (show a = b from Subtype.ext h)

/-!
**Theorem 65.2 · The universal square.** The pullback projections commute after applying f and g. Given maps a to U and b to W from a common type A making the analogous square commute, there is a unique map from A to the pullback with projections a and b.

**Proof.** The compatibility certificate at a point states commutativity. For the universal map take b at the input as the parameter and a at the input as the fiber coordinate. Equip it with the assumed equation. Both projections reduce to the prescribed functions. For uniqueness apply Lemma 65.1 pointwise using the two projection equations.
-/

theorem modlUniversal (f : U → V) (g : W → V) (a : A → U) (b : A → W)
    (h : ∀ z, f (a z) = g (b z)) :
    (∀ p, f (modlFirst f g p) = g (modlBase f g p)) ∧
      ∃ d : A → modlPull f g, modlFirst f g ∘ d = a ∧
        modlBase f g ∘ d = b ∧
        ∀ k, modlFirst f g ∘ k = a → modlBase f g ∘ k = b → k = d := by
  refine ⟨fun p => p.2.property, fun z => ⟨b z, a z, h z⟩, rfl, rfl, ?_⟩
  intro k u v
  exact funext fun z => modlPullExt f g _ _ (congrFun u z) (congrFun v z)

/-!
## Inspecting the new fibers

The map of interest is the second projection, also called the base change of f along g. The formal fiber of this map over w remembers a parameter w it has already been told. We need to remove the resulting redundancy without treating terms in different fibers as if they already had the same type.

The comparison below takes the first projection of the recorded pullback point. To obtain the right output certificate, compose the old certificate with the result of applying g to the parameter equality.
-/

def modlFiberIso (f : U → V) (g : W → V) (w : W) :
    Iso (Fiber (modlBase f g) w) (Fiber f (g w)) :=
  ⟨fun a => ⟨a.val.2.val, a.val.2.property.trans (congrArg g a.property)⟩,
   fun b => ⟨⟨w, b⟩, rfl⟩,
   fun a => Subtype.ext (modlPullExt f g _ _ rfl a.property.symm),
   fun _ => Subtype.ext rfl⟩

/-!
**Lemma 65.3 · The fiber comparison.** For each w the fiber of the changed map over w is isomorphic to the fiber of f over g w by a map that preserves the compatible input coordinate.

**Proof.** To forget the recorded parameter, keep the compatible input and use the equality to w to adjust its certificate. To add the parameter back, pair w with the old fiber point and provide reflexivity. The first composite returns the original pullback point by equality of the two projections. The second returns the original input by construction. Subtype extensionality handles the certificates.
-/

theorem modlFiberChange (f : U → V) (g : W → V) (w : W) :
    ∃ e : Iso (Fiber (modlBase f g) w) (Fiber f (g w)),
      ∀ p, (e.go p).val = modlFirst f g p.val := by
  exact ⟨modlFiberIso f g w, fun _ => rfl⟩

/-!
**Proposition 65.4 · Stability of covers.** Every base change of a cover is a cover.

**Proof.** For the new parameter w we are given a sealed witness of a point in the original fiber at g w. Send an actual witness back through the isomorphism of Lemma 65.3 and seal it in the new fiber. Because the target support is thin, this prescription descends to the given sealed witness by the support eliminator.
-/

theorem modlPullCover (f : U → V) (g : W → V) (c : depCover f) :
    Nonempty (depCover (modlBase f g)) := by
  refine ⟨fun w => ?_⟩
  exact depDescend (depAllSealed _) (depSeal ∘ (modlFiberIso f g w).back)
    (c (g w))

/-!
**Exercise 65.5 · Stability of embeddings.** If f is an embedding, prove that its base change along any g is an embedding.

**Solution.** Compare two elements of the new fiber after applying the comparison isomorphism. Both images lie in a thin original fiber and are equal. Cancel the isomorphism by Lemma 29.1.
-/

theorem modlPullEmbed (f : U → V) (g : W → V) (h : depEmbed f) :
    depEmbed (modlBase f g) := by
  intro w a b
  apply (strCancel (modlFiberIso f g w) _ _).mp
  exact h (g w) _ _

/-!
## Pulling back a factorization

The projection of the pullback of the image inclusion is now known to be an embedding. We need a cover from the original pullback into this second pullback. On compatible inputs the map is evident. Keep the parameter and apply the canonical map into the image to the input, preserving the compatibility equation.
-/

def modlHitOver (f : U → V) (g : W → V) (p : modlPull f g) :
    modlPull (depInclude f) g :=
  ⟨p.1, depHit f p.2.val, p.2.property⟩

/-!
**Lemma 65.6 · Covering the restricted image.** The map modlHitOver is a cover.

**Proof.** A target point contains a parameter w and an image point over g w. The latter carries sealed evidence of an original input over its first coordinate. As the goal is another support, descend from this evidence. For a representative input, compose its output equation with the compatibility of the target point. This supplies a point over w. Its image and the specified target have the same projection w. The projection of the restricted image is an embedding by Exercise 65.5, so equality of projections suffices. Seal this preimage.
-/

theorem modlHitCover (f : U → V) (g : W → V) :
    Nonempty (depCover (modlHitOver f g)) := by
  have h := modlPullEmbed (depInclude f) g (depImageProjection f)
  refine ⟨fun t => ?_⟩
  refine depDescend (depAllSealed _) ?_ t.2.val.2
  intro x
  let p : modlPull f g := ⟨t.1, x.val, x.property.trans t.2.property⟩
  have eq : modlHitOver f g p = t := (depCancellation _).mp h _ _ rfl
  exact depSeal (⟨p, eq⟩ : Fiber (modlHitOver f g) t)

/-!
**Theorem 65.7 · Images commute with base change.** The image of the changed map is isomorphic over W to the pullback of the original image inclusion. This comparison takes each canonical image point to the point obtained by modlHitOver.

**Proof.** Factor the changed map in two ways. Its canonical factorization gives a cover followed by an embedding by Chapter 10. The other uses the cover of Lemma 65.6 followed by the pulled-back embedding of Exercise 65.5. Their composites are the same projection by definition. Apply Theorem 64.7 and read the two triangles.
-/

theorem modlImageChange (f : U → V) (g : W → V) :
    ∃ e : Iso (depImage (modlBase f g)) (modlPull (depInclude f) g),
      e.go ∘ depHit (modlBase f g) = modlHitOver f g ∧
      modlBase (depInclude f) g ∘ e.go = depInclude (modlBase f g) := by
  obtain ⟨s⟩ := (depImageFactor (modlBase f g)).1
  obtain ⟨t⟩ := modlHitCover f g
  obtain ⟨e, a, b, _⟩ := modlImageUnique _ _ _ _ s t
    (depImageProjection _) (modlPullEmbed _ g (depImageProjection f)) rfl
  exact ⟨e, a, b⟩

/-!
**Exercise 65.8 · Uniqueness over the base.** Prove that any two candidate comparison maps in the direction of Theorem 65.7 which agree over W are equal, without assuming either one is invertible.

**Solution.** The projection of their target is an embedding. Cancel it from equality of the composites by the second assertion of Exercise 10.7. No inverse of either comparison appears.
-/

theorem modlComparisonUnique (f : U → V) (g : W → V)
    (a b : depImage (modlBase f g) → modlPull (depInclude f) g)
    (h : modlBase (depInclude f) g ∘ a = modlBase (depInclude f) g ∘ b) :
    a = b := by
  exact (depForced id _ a b).2 (modlPullEmbed _ g (depImageProjection f)) h

/-!
# 66. Local tests for invisible maps

If all that an observer sees is support, replacing an inhabited set by any other inhabited set is undetectable. An observer allowed to focus on a single fiber may still detect a difference. The distinction is the difference between asking whether anything was recorded and asking whether anything was recorded with a particular value.

In this final calculation about modalities we will prove that a map is a cover exactly when every base change of it becomes invertible under support. We will also exhibit a pullback that support fails to preserve. These two phenomena coexist even though images commute with every base change.

## Inversion by a reflector

Call a map inverted by L when its reflected map is the forward function of an isomorphism. This tests the actual map produced by the universal property. An arbitrary abstract isomorphism between the reflected objects would give less information for a general reflector.

When both reflected objects are mere propositions, any function between them that has a map in the reverse direction is an isomorphism. There is no equation left to check beyond thinness. For support this observation gives a computationally convenient criterion.
-/

def modlInverted (L : modlReflector.{u}) (f : U → V) : Prop :=
  ∃ e : Iso (L.obj U) (L.obj V), e.go = modlMap L f

/-!
**Theorem 66.1 · The global test.** A map f from U to V is inverted by support if and only if there exists a function from V to the support of U.

**Proof.** From the isomorphism send y to the inverse image of its sealed class. Conversely a function from V to the support of U extends along sealing because the support of U is thin. Use this extension as inverse to the reflected map. The two composites agree with the identities by the thinness of their respective targets.
-/

theorem modlGlobalTest (f : U → V) :
    modlInverted modlSupport f ↔ Nonempty (V → depSupport U) := by
  constructor
  · rintro ⟨e, _⟩
    exact ⟨fun y => e.back (depSeal y)⟩
  · rintro ⟨k⟩
    exact ⟨⟨modlMap modlSupport f, depDescend (depAllSealed U) k,
      fun _ => depAllSealed U _ _, fun _ => depAllSealed V _ _⟩, rfl⟩

/-!
**Proposition 66.2 · Every cover passes the global test.** A cover is inverted by support.

**Proof.** At y the cover certificate supplies a sealed point of the fiber. Descend the function that takes an actual fiber point to the sealed class of its input. The target is thin, so descent is allowed. This gives precisely the function required by Theorem 66.1.
-/

theorem modlCoverInverted (f : U → V) (c : depCover f) :
    modlInverted modlSupport f := by
  apply (modlGlobalTest f).mpr
  exact ⟨fun y => depDescend (depAllSealed U)
    (fun x : Fiber f y => depSeal x.val) (c y)⟩

/-!
**Counterexample 66.3 · A missing output is invisible globally.** The map from Unit to Bool selecting false is inverted by support but has no cover certificate.

**Proof.** The constant function returning the sealed unit passes Theorem 66.1. A cover certificate evaluated at true would give a sealed preimage of true. Quotient induction into the proposition False reduces the contradiction to an actual preimage, whose certificate identifies false with true.
-/

theorem modlBlind :
    let f := fun _ : Unit => false
    modlInverted modlSupport f ∧ ¬ Nonempty (depCover f) := by
  intro f
  refine ⟨(modlGlobalTest f).mpr ⟨fun _ => depSeal ()⟩, ?_⟩
  rintro ⟨c⟩
  have impossible (q : depSupport (Fiber f true)) : False := by
    induction q using Quot.ind with
    | _ a =>
      have bad : false = true := a.property
      cases bad
  exact impossible (c true)

/-!
## Testing after every restriction

A more demanding observer can choose any map g from W to V and test whether the changed projection becomes invertible. We first prove sufficiency of a small class of tests. For each y take the constant function from V to V with value y. When V is empty there are no required y and a cover certificate is an empty family.

**Lemma 66.4 · Constant probes suffice.** Suppose for every y the pullback of f along the constant function on V with value y is inverted by support. Then f is a cover.

**Proof.** For each y the global test gives a function taking any input of V to a sealed point of the pullback. Evaluate it at y. The second component of an actual pullback point is a point of the fiber of f at y because the probe is constant. Project that component under the seal by descent. This produces the required certificate. The formal proof uses choice to select the functions given by the global tests simultaneously.
-/

theorem modlProbe (f : U → V)
    (h : ∀ y, modlInverted modlSupport (modlBase f (fun _ : V => y))) :
    Nonempty (depCover f) := by
  refine ⟨fun y => ?_⟩
  let g : V → V := fun _ => y
  let k := Classical.choice ((modlGlobalTest (modlBase f g)).mp (h y))
  exact depDescend (depAllSealed (Fiber f y))
    (fun p : modlPull f g => depSeal p.2) (k y)

/-!
**Theorem 66.5 · Stable inversion detects covers.** The map f admits a cover certificate exactly when every base change of f along a small type is inverted by support.

**Proof.** In one direction all base changes of a cover remain covers by Proposition 65.4 and hence are inverted by Proposition 66.2. In the other direction take the constant probes of Lemma 66.4.
-/

theorem modlStableTest (f : U → V) :
    Nonempty (depCover f) ↔
      ∀ {X : Type u} (g : X → V),
        modlInverted modlSupport (modlBase f g) := by
  constructor
  · rintro ⟨c⟩ X g
    obtain ⟨d⟩ := modlPullCover f g c
    exact modlCoverInverted _ d
  · intro h
    exact modlProbe f (fun y => h (fun _ : V => y))

/-!
**Exercise 66.6 · An embedding under stable inversion.** Prove that an embedding passing every base change test is itself an isomorphism of sets in the sense of admitting a two-sided inverse.

**Solution.** Theorem 66.5 supplies the cover certificate. Every original fiber was already thin by the embedding condition, so the certificate recovers unique preimages. Apply Theorem 10.2.
-/

theorem modlRecover (f : U → V) (e : depEmbed f)
    (h : ∀ {X : Type u} (g : X → V),
      modlInverted modlSupport (modlBase f g)) :
    ∃ i : Iso U V, i.go = f := by
  obtain ⟨c⟩ := (modlStableTest f).mpr h
  exact depUniquePreimage f e c

/-!
## A pullback square that disappears

A reflector is left exact if it preserves finite limits. In particular the reflection of a pullback must be a pullback of the reflected maps. The failure below is stronger than the failure of one proposed comparison map. The two candidate objects are separated by inhabitation.

**Exercise 66.7 · Disjoint points.** Pull back the constant false and constant true maps from Unit to Bool against each other. Show that the support of their pullback is empty but that the pullback of their reflected maps has a point.

**Solution.** A representative of a point in the first support would include equality of false and true. Quotient induction gives a contradiction from any sealed such point. For the second pullback take the sealed unit on both sides. Their images are in the support of Bool, where all elements are equal. This supplies the compatibility certificate.
-/

theorem modlDisjoint :
    let f := fun _ : Unit => false
    let g := fun _ : Unit => true
    (¬ Nonempty (depSupport (modlPull f g))) ∧
      Nonempty (modlPull (modlMap modlSupport f) (modlMap modlSupport g)) := by
  intro f g
  constructor
  · rintro ⟨p⟩
    induction p using Quot.ind with
    | _ z =>
      have bad : false = true := z.2.property
      cases bad
  · exact ⟨⟨depSeal (), depSeal (), depAllSealed Bool _ _⟩⟩

/-!
**Corollary 66.8 · Failure of left exactness.** For some pair of maps into a common codomain no isomorphism exists between the support of their pullback and the pullback of their reflected maps.

**Proof.** Use the disjoint points of Exercise 66.7. Apply the proposed inverse of an isomorphism to the exhibited point of the second object. This would inhabit the first object, contradicting its emptiness.
-/

theorem modlNotLex :
    ∃ f g : Unit → Bool, ¬ Nonempty
      (Iso (depSupport (modlPull f g))
        (modlPull (modlMap modlSupport f) (modlMap modlSupport g))) := by
  refine ⟨fun _ => false, fun _ => true, ?_⟩
  rintro ⟨e⟩
  obtain ⟨x⟩ := modlDisjoint.2
  exact modlDisjoint.1 ⟨e.back x⟩

/-!
Theorem 65.7 preserved an image by keeping its base fixed during the formation of support in each fiber. Exercise 66.7 took the support of the base itself. Collapsing the two values in Bool created a new compatibility equation and thereby created a point. This is why fiberwise reflection and reflection of an entire diagram answer different questions.

The computations above concern sets and their support. For the higher theory, including the relation between reflective subuniverses, modalities and factorization systems, see Rijke, Shulman and Spitters, [Modalities in homotopy type theory](https://arxiv.org/abs/1706.07526). In a higher version a filler must include a comparison of the paths witnessing the two triangles with the path witnessing the original square. Ordinary proof irrelevance removed that comparison from Chapter 64.
-/

/-!
# 67. Three sides of a square

We can prove that transporting a Boolean around a particular loop gives its negation. Can we also execute that transport? In a theory where univalence is introduced as a constant with no reduction rules, an expression involving the constant can remain stuck even after its mathematical value has been determined by a path. A computational account asks for rules that operate on such expressions. We end the course by separating the geometric data of the problem from the computation of a value.

## A dimension variable

In the cubical viewpoint use a dimension i with endpoints 0 and 1. A path in X from a to b can be described by a term depending on i whose endpoint restrictions are a and b. In a dependent path the type X itself may vary with i. A second dimension j permits a square. Restricting i and j to endpoints in either order must give compatible answers at each corner.

The dimension is a formal coordinate. A Boolean case distinction on it would be disastrous. Given a and b in any type, such a distinction would define a line with endpoints a and b. In particular it would connect false to true, contradicting the separating family of Chapter 18. The fact that one can examine two boundary faces does not entitle one to define a term by arbitrary cases on the interior.

One advantage of a coordinate description is the form of function extensionality. Given a path h x from f x to g x for each x, fix i and take the function sending x to the value of h x at i. At i equal to 0 this gives f, and at 1 it gives g by function eta. Evaluating the line at a fixed x recovers h x. Conversely, applying this construction to the pointwise evaluations of a line of functions reconstructs the original line by eta. Compare this direct interchange of arguments with the derivation in Chapter 17.

## Open boundaries

Imagine an upper edge p from i to j, a left edge q from i to k and a right edge r from j to l. Which lower edge from k to l will make the two routes agree? To compute with paths one needs a way to extend compatible partial data. Cubical composition in a varying family has to respect all specified faces and substitutions. Let us first solve the strictly one-dimensional version of that problem, with arrows in a groupoid and commutativity as the whole condition on a square.
-/

def boxBottom (G : GrpBase O) (p : G.Hom i j)
    (q : G.Hom i k) (r : G.Hom j l) : G.Hom k l :=
  G.seq (G.inv q) (G.seq p r)

/-!
**Theorem 67.1 · The missing edge.** In a groupoid there is a unique lower edge s for which travelling along q then s equals travelling along p then r.

**Proof.** Starting at k traverse the left side backwards and then follow the two known edges. Prepending q cancels the initial reversal and recovers the desired composite. Cancel q on the left to see that every solution agrees with this one.
-/

theorem boxUnique (G : GrpBase O) (p : G.Hom i j)
    (q : G.Hom i k) (r : G.Hom j l) :
    ∃ s : G.Hom k l, G.seq q s = G.seq p r ∧
      ∀ t, G.seq q t = G.seq p r → t = s := by
  have fit : G.seq q (boxBottom G p q r) = G.seq p r := by
    unfold boxBottom
    rw [← G.assoc, G.outBack, G.start]
  exact ⟨_, fit, fun s h => grpCancelHead G q s _ (h.trans fit.symm)⟩

/-!
**Lemma 67.2 · The edge in a family.** Let a family of sets act on the groupoid. Carrying an element from the upper left down and across the computed edge gives exactly its value after travelling across the top and down the right.

**Proof.** First combine the two actions on the left. Expand the computed edge and cancel q with its inverse. The stationary arrow disappears and the action of the two remaining arrows separates in travel order.
-/

theorem boxAct {T : O → Type gw} (F : GrpFamily G T)
    (p : G.Hom i j) (q : G.Hom i k) (r : G.Hom j l) (a : T i) :
    F.act (boxBottom G p q r) (F.act q a) = F.act r (F.act p a) := by
  rw [← F.act_seq]
  unfold boxBottom
  rw [← G.assoc, G.outBack, G.start, F.act_seq]

/-!
**Exercise 67.3 · Paste two open squares.** Suppose p and t are successive top edges. The outer sides are q and u and the shared vertical edge is r. Compare the composite of the separately computed lower edges with the lower edge computed after erasing the shared side.

**Solution.** Write the two lower edges in order. The shared side r occurs once forwards and then immediately backwards. Reassociate until these cancel. The remaining expression goes up the left side, along both top edges and down the right side.
-/

theorem boxPaste {m n : O} (G : GrpBase O) (p : G.Hom i j)
    (t : G.Hom j m) (q : G.Hom i k) (r : G.Hom j l) (u : G.Hom m n) :
    G.seq (boxBottom G p q r) (boxBottom G t r u) =
    boxBottom G (G.seq p t) q u := by
  unfold boxBottom
  simp only [G.assoc]
  rw [← G.assoc r, G.outBack, G.start]

/-!
**Exercise 67.4 · A square with unchanged endpoints.** In the groupoid of small sets, take the top edge to be the identity of Bool. Take both vertical edges to be the interchange. Find the lower edge. What happens if only the left edge is changed to the identity?

**Solution.** The first trip reverses an interchange, keeps the resulting label and interchanges again. The result is the identity. In the second trip only the final interchange remains. Evaluate both functions on both constructors and use extensionality of isomorphisms.
-/

theorem boxTwoBits :
    boxBottom (grpSet.{0}) (i := Bool) (j := Bool) (k := Bool) (l := Bool)
      (grpId Bool) uaSwap uaSwap = grpId Bool ∧
    boxBottom (grpSet.{0}) (i := Bool) (j := Bool) (k := Bool) (l := Bool)
      (grpId Bool) (grpId Bool) uaSwap = uaSwap := by
  constructor <;> apply grpIsoExt <;> intro b <;> cases b <;> rfl

/-!
A groupoid gave a unique answer because the square condition was equality of arrows. For arbitrary higher types a square filling is itself data and may participate in a cube. A cubical composition operation must be stable when more dimensions are present. The four calculations above are useful tests on its shadow in a groupoid. They provide no construction of the full operation.

# 68. Gluing a change of representation

One end of a path of types stores a bit as a Boolean. The other end stores it as one of two tags. We know how to translate in both directions. The question now is how to make the translation visible in the behavior of transport.

## What Glue supplies

Here is the interface of the cubical construction we need. We use the terminology of Cohen, Coquand, Huber and Mörtberg, with the two-endpoint form familiar from Cubical Agda. A base type B is available everywhere. On a specified collection of faces one has a type T and an equivalence from T to B, compatible on intersections. The Glue type agrees with T on those faces. It has an ungluing map to B whose restriction there is the given equivalence. This map is itself an equivalence. These are rules and properties of the cubical construction, taken as input here. Deriving its composition operation for arbitrary partial elements is beyond the present calculation.

Take an equivalence e from A to B. With i varying, use A and e on the face i equal to 0, and B and the identity on the face i equal to 1. The faces are disjoint. Gluing over B gives a line L from A to B. To see the computation, start with a in A. A dependent lift along L starts at a and ends at its transported value t. Unglue this entire lift pointwise. The resulting line is in the fixed type B, starts at e a and ends at t. Its reversal is precisely the desired comparison of transport with e a. The use of a lift is justified by cubical filling, or by based path induction for the family of types with a specified starting point.

There is an important distinction between a path giving this computation and literal reduction of a term. Even in a computational system the rule for a general argument can leave transport along a constant family. The displayed computation uses a path and therefore does not depend on that last transport reducing by definition.

## From this computation to full univalence

Chapter 14 showed that a section of one arbitrary map need not be its inverse. Why, then, can the computation just given suffice? The extra input is a construction for every target B, varying uniformly with B. Assume function extensionality, available from the interval description. For fixed A let P be the sum over B of paths from A to B, and Q the sum over B of equivalences from A to B. Both sums are taken in a universe large enough for the codes.

Send P to Q by idtoeqv in the second component. Send Q back using the glued line. The round trip on Q has an identification with the identity. Indeed the first component stays fixed, the pointwise computation gives a function path by extensionality, and isEquiv is a proposition by Chapter 19. The other structure fields therefore agree over this path. But P is contractible by based path induction. Consequently Q contracts by the retract argument of Chapter 17. Apply the final identity-system calculation of that chapter to the family of equivalences out of A, based at the identity. Its encoding map is idtoeqv by J. This proves univalence. Uniformity in the target, absent from the single-map example, made the total-space argument possible.

## What can be run in Lean

Model a representation change by a span of isomorphisms from two carriers into a common semantic type W. The map from U to V must preserve the result of observation in W. This gives a small executable version of the endpoint calculation. It contains no primitive interval.
-/

def glueCross (a : Iso U W) (b : Iso V W) : Iso U V :=
  grpSeq a (grpInv b)

/-!
**Theorem 68.1 · The comparison over a common type.** An output y has the same image under b as the input x has under a exactly when y is the result of crossing the span.

**Proof.** From coincidence of images apply the inverse of b and cancel. In the other direction evaluate b after its own inverse at a x.
-/

theorem glueObservation (a : Iso U W) (b : Iso V W) (x : U) (y : V) :
    b.go y = a.go x ↔ y = (glueCross a b).go x := by
  change b.go y = a.go x ↔ y = b.back (a.go x)
  constructor
  · intro h
    exact (b.left y).symm.trans (congrArg b.back h)
  · intro h
    rw [h,b.right]

/-!
**Corollary 68.2 · The right face is the identity.** When the target already is the common type and uses the identity comparison, crossing the span recovers the given isomorphism.

**Proof.** On each input, decoding by the identity returns the observed value. Use the criterion that the forward function determines the isomorphism.
-/

theorem glueEnd (a : Iso U V) : glueCross a (grpId V) = a := by
  apply grpIsoExt
  intro x
  rfl

/-!
**Exercise 68.3 · A second common type.** Relabel W by any isomorphism d. Prove that changing both observation maps by d leaves the crossing unchanged.

**Solution.** The new crossing first observes x, then applies d, then undoes d before returning along b. Cancel this middle pair. The calculation is pointwise, so extensionality applies.
-/

theorem glueCommon {Z' : Type u} (a : Iso U W) (b : Iso V W) (d : Iso W Z') :
    glueCross (grpSeq a d) (grpSeq b d) = glueCross a b := by
  apply grpIsoExt
  intro x
  exact congrArg b.back (d.left (a.go x))

/-!
**Exercise 68.4 · Eliminate an intermediate representation.** Given three observations a, b and d into W, show that crossing from a to b and then from b to d agrees with the direct crossing.

**Solution.** The intermediate step decodes and re-encodes the observation of x in W. Use the right inverse law for b. This is the opposite cancellation from the one used for changing the observation type.
-/

theorem glueMiddle {Z' : Type u} (a : Iso U W) (b : Iso V W) (d : Iso Z' W) :
    grpSeq (glueCross a b) (glueCross b d) = glueCross a d := by
  apply grpIsoExt
  intro x
  exact congrArg d.back (b.right (a.go x))

/-!
# 69. Which measurements detect a path?

The two boxes are back on the table. This time we can choose the questions to ask after each trip. An observer reports a color, a weight or an entire label. We want to know whether two routes that agree in every report must really be the same route. One could store every label forever. Mathematics suggests a less costly test. It also explains why measuring a single yes-or-no property sometimes suffices and sometimes loses essential information.

## Separating observations

At the destination let a collection of observations take values in an arbitrary type. Call it separating when any two points with the same answers to all questions are equal. Equality of reports is tested with each possible starting input held fixed. Averaging over the inputs would be a different experiment.

In the next statements the variable J indexes observation procedures and the variable R₀ denotes the answer type. All observations use the same answer type, although a dependent variant is possible. We use the groupoid and family from Chapters 20–23.
-/

def seesPoints {J R₀ : Type} (obs : J → V → R₀) : Prop :=
  ∀ x y, (∀ a, obs a x = obs a y) → x = y

/-!
**Theorem 69.1 · Detecting an isomorphism.** Suppose observations separate points of V. Two isomorphisms from U to V agree exactly when every observation gives identical answers on their images of every input.

**Proof.** Equality permits substitution. Conversely fix an input and apply separation to its two images. The forward maps now agree at each point. Extensionality of isomorphisms supplies equality of the records, including the inverses.
-/

theorem seenIso {J R₀ : Type} (obs : J → V → R₀) (sep : seesPoints obs)
    (a b : Iso U V) :
    a = b ↔ ∀ x z, obs z (a.go x) = obs z (b.go x) := by
  constructor
  · rintro rfl x z
    rfl
  · intro h
    exact grpIsoExt a b (fun x => sep _ _ (h x))

/-!
**Corollary 69.2 · A test of paths.** For a faithful groupoid family, if a separating collection of observations at the target cannot distinguish the actions of two parallel paths on any input, those paths agree.

**Proof.** The preceding theorem gives equality of the two transport isomorphisms. Faithfulness lifts this equality to the two original arrows. Each of the two assumptions has a distinct use.
-/

theorem seenArrow {J R₀ : Type} (F : GrpFamily G L) (hF : grpFaithful F)
    (obs : J → L j → R₀) (sep : seesPoints obs) (p q : G.Hom i j)
    (h : ∀ x z, obs z (F.act p x) = obs z (F.act q x)) : p = q := by
  apply hF i j p q
  exact (seenIso obs sep (grpTransport F p) (grpTransport F q)).mpr h

/-!
**Exercise 69.3 · The cheapest Boolean experiment.** For a Boolean automorphism, show that observing only the image of false determines the automorphism. This time we are restricting the input, in addition to taking the identity observation at the output.

**Solution.** Each automorphism sends true somewhere different from the image of false. If the two images of false agree, then the two images of true must agree since only one Boolean differs from a specified Boolean. This proves equality on both inputs. The proof uses the inverse laws to establish the two inequalities.
-/

theorem seenBit (a b : Iso Bool Bool) (h : a.go false = b.go false) :
    a = b := by
  have diff (e : Iso Bool Bool) : e.go true ≠ e.go false := by
    intro k
    have bad : true = false :=
      (e.left true).symm.trans ((congrArg e.back k).trans (e.left false))
    cases bad
  apply grpIsoExt
  intro x
  cases x
  · exact h
  · have ha := diff a
    have hb := diff b
    rw [← h] at hb
    cases e : a.go false <;> rw [e] at ha hb <;>
      cases e₁ : a.go true <;> cases e₂ : b.go true <;>
      simp_all

/-!
**Exercise 69.4 · The third box.** On a three-element carrier find two distinct isomorphisms that give the same answer on the first box. The first box is represented by none, and the others by the two Boolean values inside some.

**Solution.** Extend negation by fixing none, then compare with the identity. Two repetitions restore the input by cases. On some false the outputs are distinct constructors inside some, and this single discrepancy precludes equality.
-/

theorem seenThree :
    ∃ a b : Iso (Option Bool) (Option Bool),
      a.go none = b.go none ∧ a ≠ b := by
  let k : Option Bool → Option Bool := Option.map Bool.not
  have inv : ∀ x, k (k x) = x := by
    rintro (_ | (_ | _)) <;> rfl
  refine ⟨⟨k,k,inv,inv⟩, grpId _, rfl, ?_⟩
  intro h
  have bad : some true = some false := congrArg (fun e => e.go (some false)) h
  cases bad

/-!
## A sharp bound without counting permutations

Imagine allowing every input except possibly one. To determine the image of the last input, take its image under the first isomorphism and ask which point maps there under the second. Every tested point has already been accounted for. Injectivity leaves only the untested point. This argument makes no use of finiteness.

**Theorem 69.5 · All but one.** Fix x in U. Given isomorphisms a and b from U to V which agree away from x, and a decision procedure for equality to x, the two isomorphisms coincide.

**Proof.** Put y equal to the inverse image under b of a x. If y differs from x then a y equals b y by hypothesis, and b y equals a x by construction. Injectivity of a forces y equal to x, a contradiction. Decide which case holds to conclude y equals x. The equation b y equals a x gives equality at x and we already have it everywhere else. The decision procedure is included explicitly so the negative argument does not hide a use of double negation elimination.
-/

theorem seenOmitOne (a b : Iso U V) (x : U)
    (test : ∀ y, Decidable (y = x)) (h : ∀ y, y ≠ x → a.go y = b.go y) :
    a = b := by
  let y := b.back (a.go x)
  have ey : b.go y = a.go x := b.right (a.go x)
  have yx : y = x := by
    cases test y with
    | isTrue e => exact e
    | isFalse ne =>
      have k := (h y ne).trans ey
      exact (a.left y).symm.trans ((congrArg a.back k).trans (a.left x))
  apply grpIsoExt
  intro z
  cases test z with
  | isFalse ne => exact h z ne
  | isTrue e => rw [e, ← ey, yx]

/-!
**Exercise 69.6 · A hidden swap survives processing.** Suppose an experiment on Option Bool only ever asks for the value at none. It may apply any function to that output. Prove that the two isomorphisms from the three-box experiment still evade every such attempt to distinguish them.

**Solution.** Keep the same two witnesses. Applying any function to the equality of their observed values preserves that equality. Their inequality as isomorphisms remains unchanged. Processing the measured value cannot recover a distinction that the input choice has already discarded.
-/

theorem seenPostprocess :
    ∃ a b : Iso (Option Bool) (Option Bool), a ≠ b ∧
      ∀ g : Option Bool → Bool, g (a.go none) = g (b.go none) := by
  obtain ⟨a,b,h,ne⟩ := seenThree
  exact ⟨a,b,ne,fun g => congrArg g h⟩

/-!
## What the answer depends on

For all permutations of a finite labeled set, two unobserved inputs can be exchanged while fixing every observed input. To see this, return the second on the first, the first on the second, and the input itself elsewhere. Distinctness and decidable equality justify the three cases, and in each case the second application returns the original input. Thus the all-but-one bound is sharp for that experiment. In contrast, on a generated clock preserving the update, the image of a generator suffices. The commuting square propagates it to every successive reading. The extra structure reduces the possible comparisons.

The philosophical force of univalence can be overstated if one suppresses the comparison map. An experiment with labels can distinguish only what reaches those labels. A faithful decoding lets experimental agreement imply equality of arrows. Fullness says that a proposed reversible relabeling is realized by some arrow. In a universe of higher types the entire fiber of that comparison must contract. The distinction between these assertions is the distance we have travelled since the first swap.
-/

/-!
# 70. A guide for further work

## Three ways to revisit the book

**An identity problem.** Given a new kind of structure, write down what an equivalence should preserve. Choose a base of carriers. Decide which fields specify data and which assert properties. Compute transport along an equivalence on the data fields before simplifying any proof fields. Then try to identify your preservation condition with the transport equation. Chapters 19, 29 and 32 show the three places where this can fail. A field can carry more information than a proposition, the variance of an argument can be reversed, or a purported comparison can forget a certificate.

**A classification problem.** Begin with one representative and list its automorphisms. Give an example in which choosing an origin changes that list. Check which part of the classification uses an actual family of choices and which only uses a mere existence statement. Compare Chapters 28, 36, 47 and 54. A classification by representatives alone may be adequate for counting objects, yet inadequate for transporting a dependent construction between them.

**A computation problem.** Specify a family over a generating path. Evaluate its action on one input. Check that the action respects inverses and composites. Determine the observations that distinguish the possible results. Finally ask whether a value reduces by computation or is identified by a theorem. Compare the groupoid calculation in Chapter 26, the integer cover in Chapter 38 and the gluing calculation in Chapter 68. Each produces information at an endpoint, but the justifications are different.

## Subject index

Numbers below refer to chapters so that the index works in print and on a reflowable screen. The second phrase on each line identifies a useful comparison or application.

**Action on paths** 7, 15, 21. For a square with a missing edge see 67.

**Automorphisms** 18, 26, 36, 51. For the effect of an incomplete observation see 69.

**Choice** 18, 28, 47, 52, 55–58. For the distinction between witnesses and mere existence see 9.

**Circle** 37–42. For a comparison of its loop action with that of a bundle see 52–54.

**Classifiers** 59–62. Compare the total space construction in 24.

**Coherence** 7, 15–16, 25, 67. The inverse correction is in 15.

**Contractibility** 5–6, 11–14, 17. For a retract of a contractible type see 17 and 68.

**Decidability** 56–58. For a use in identifying an omitted input see 69.

**Dependent pairs** 5–6, 13, 19, 24. For accumulation of certificates see 32 and 59.

**Equivalence** 2, 5, 13–16. The reason for defining equivalence by fibers is most visible in 15.

**Extensionality** 4, 8, 17, 67. Compare pointwise calculation and the dependent product argument.

**Factorization** 10, 63–66. For base change of families see 60.

**Groupoids** 20–28, 51. For the difference between arrows and paths of objects see 43.

**Higher inductive types** 37–40. The elimination rule for the circle is stated in 37.

**Induction** 1, 11–13, 16, 25. For a failed use on a loop with fixed endpoints see 37.

**Monodromy** 38, 41–42, 54. For descent of a section see 28.

**Propositions** 4, 9, 19, 55, 63. For a test of whether a field is a property see 19.

**Rezk completion** 45–48. See also the representable functor argument in 44.

**Structure identity** 3–4, 29–36, 51. Compare pointed and unpointed carriers in 19 and 36.

**Torsors** 49–54. For the elementary origin problem see 33–36.

**Transport** 1–3, 6–7, 15–16, 21, 29, 68. For computation along a generating loop see 38.

**Univalence** 13–19, 22–23, 32, 43, 62, 68. For the native equality obstruction see 2 and 12.

## Annotated bibliography

**The Univalent Foundations Program.** [Homotopy Type Theory. Univalent Foundations of Mathematics](https://homotopytypetheory.org/book/), Institute for Advanced Study, 2013. Chapters 2–4 develop paths and equivalences. Sections 4.9 and 9.8 are particularly useful for comparing the arguments for function extensionality and structure identity.

**Martín Hötzel Escardó.** [Introduction to Univalent Foundations of Mathematics with Agda](https://arxiv.org/abs/1911.00580). A formal treatment in an intensional setting. Compare the types of witnesses with the Lean interfaces used here.

**Martin Hofmann and Thomas Streicher.** [The groupoid interpretation of type theory](https://ncatlab.org/nlab/files/HofmannStreicherGroupoidInterpretation.pdf), in Twenty-Five Years of Constructive Type Theory, 1998. A route from the groupoid calculations in Chapters 20–28 to the interpretation of dependent type theory itself.

**Chris Kapulkin and Peter LeFanu Lumsdaine.** [The simplicial model of univalent foundations, after Voevodsky](https://arxiv.org/abs/1211.2851). Read for the coherence and universe issues that arise beyond the groupoid case.

**Daniel R. Licata and Michael Shulman.** [Calculating the fundamental group of the circle in homotopy type theory](https://arxiv.org/abs/1301.3443). Compare the role of the universe in building the cover with the role of the circle eliminator in defining the decoder.

**Benedikt Ahrens, Chris Kapulkin and Michael Shulman.** [Univalent categories and the Rezk completion](https://arxiv.org/abs/1303.0584). Develops the general theorem behind the thin examples in Chapters 45–48.

**Camil Champin, Samuel Mimram and Emile Oleon.** [Delooping presented groups in homotopy type theory](https://arxiv.org/abs/2405.03264). Further work on presentations and classifying types after the torsor chapters.

**Michael Hedberg.** [A coherence theorem for Martin-Löf’s type theory](https://doi.org/10.1017/S0956796898003153), Journal of Functional Programming 8, 413–436, 1998. For the role of decidability in path uniqueness.

**Radu Diaconescu.** [Axiom of choice and complementation](https://doi.org/10.1090/S0002-9939-1975-0373893-X), Proceedings of the American Mathematical Society 51, 176–178, 1975. The categorical setting for the logical phenomenon of Chapter 58.

**Egbert Rijke and Bas Spitters.** [Sets in homotopy type theory](https://arxiv.org/abs/1305.3835). Discusses the size and homotopy levels of classifiers.

**Egbert Rijke, Michael Shulman and Bas Spitters.** [Modalities in homotopy type theory](https://arxiv.org/abs/1706.07526). A general treatment of reflective subuniverses and factorization systems.

**Cyril Cohen, Thierry Coquand, Simon Huber and Anders Mörtberg.** [Cubical type theory. A constructive interpretation of the univalence axiom](https://arxiv.org/abs/1611.02108). For composition and the full construction of Glue.

**The Agda team.** [Cubical Agda](https://agda.readthedocs.io/en/latest/language/cubical.html). Consult the account of Glue for the computational form of the endpoint calculation.

**The Lean team.** [Propositions in the Lean language reference](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/). Read the treatment of proof irrelevance alongside Chapters 2 and 13 to locate the boundary between ordinary equality and explicit path data.
-/

end F23
