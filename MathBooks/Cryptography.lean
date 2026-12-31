import Std

namespace MathBooks.Cryptography

/-!
# Cryptography · Correctness and security interfaces

Undergraduate, year four. December 2026 study edition for Lean 4.36.0.

This original C9 companion develops six small models used to state and check
cryptographic guarantees. The prerequisites are functions, finite probability,
and elementary propositional logic. Read Chapters 1 and 2 for confidentiality,
then Chapters 3 and 4 for verification and transcript properties. Chapter 5
connects verification to protocol state. Each chapter pairs an English
argument with a Lean declaration, including the exercises.

A recurring question is what the conclusion actually promises. A successful
round trip is a statement about values. Equal ciphertext probabilities are
a statement about observations. Acceptance by a protocol is a statement about
an entire policy, including the surrounding state.
-/

/-!
## 1. Correctness of reversible transformations

How do we express the promise that a recipient can recover the message?
Let M be the message type and C the ciphertext type. A function E sends
M to C, and D sends C to M. For a fixed key, correctness means D(E(m)) = m
for every m. This formulation also covers different message and ciphertext
types. In Lean, the fixed-key pair is a structure with a proof field.
-/

structure Reversible (M C : Type) where
  encrypt : M → C
  decrypt : C → M
  roundTrip : ∀ message, decrypt (encrypt message) = message

/-!
**C9.1.1. Uniqueness of recovery.** For a correct reversible transformation,
equal ciphertexts of two messages imply equal messages. Apply D to the
ciphertext equality. Each side becomes its original message by correctness.
The proof uses congruence of functions and two rewrites.
-/
theorem encrypt_injective {M C : Type} (scheme : Reversible M C)
    {left right : M} (h : scheme.encrypt left = scheme.encrypt right) :
    left = right := by
  have decoded := congrArg scheme.decrypt h
  simpa only [scheme.roundTrip] using decoded

/-!
Suppose an application puts a reversible encoding around a ciphertext.
It encodes the output of the inner transformation and decodes the outer
layer first. This order makes the two adjacent outer operations cancel.
-/
def Reversible.compose {M C W : Type} (inner : Reversible M C)
    (outer : Reversible C W) : Reversible M W where
  encrypt message := outer.encrypt (inner.encrypt message)
  decrypt wire := inner.decrypt (outer.decrypt wire)
  roundTrip message := by rw [outer.roundTrip, inner.roundTrip]

/-!
**Exercise C9.1.E1.** Suppose a second decoder D' also recovers the original
message for every legitimate ciphertext. Show D and D' agree on the image
of E. Hint. Substitute the corresponding message into both correctness
properties. Solution. Write the ciphertext as E(m). Both decoders return m,
so their outputs are equal by transitivity.
-/
theorem decoders_agree_on_image {M C : Type} (scheme : Reversible M C)
    (other : C → M) (correct : ∀ message, other (scheme.encrypt message) = message)
    (message : M) :
    scheme.decrypt (scheme.encrypt message) = other (scheme.encrypt message) := by
  rw [scheme.roundTrip, correct]

/-!
## 2. A finite perfect-secrecy model

Imagine encrypting one bit by adding a fresh fair key bit modulo two. For
each fixed message, the ciphertext is one of two equally likely outcomes.
Perfect secrecy here means the ciphertext distribution is identical for
either message. We prove that assertion by counting keys. In this example
counting is sufficient because each key has the same probability, one half.

The construction uses exclusive OR, defined by the rule that its output is
true exactly when its input bits differ. The same operation decrypts.
-/
def pad (message key : Bool) : Bool := Bool.xor message key

/-!
**C9.2.1. Pad correctness.** If the key is false, XOR leaves its input
unchanged. If the key is true, XOR flips it. Two flips restore the message.
Lean checks both message values under each of the two key values.
-/
theorem pad_roundTrip (message key : Bool) :
    pad (pad message key) key = message := by
  cases message <;> cases key <;> rfl

/-!
For each message and ciphertext the list below keeps precisely the matching
keys. Its length is the numerator of the ciphertext probability when the
key is fair.
-/
def matchingKeys (message ciphertext : Bool) : List Bool :=
  [false, true].filter fun key => pad message key == ciphertext

/-!
**C9.2.2. Uniformity.** For a false message, the ciphertext equals the key.
For a true message, the ciphertext equals its opposite. In either case,
exactly one key yields any specified ciphertext. Therefore each ciphertext
has probability one half for either message. The sampling rule supplies
the probability interpretation of the checked integer identity.
-/
theorem matchingKeys_length (message ciphertext : Bool) :
    (matchingKeys message ciphertext).length = 1 := by
  cases message <;> cases ciphertext <;> rfl

/-!
**Exercise C9.2.E1.** Formulate observation equality for two arbitrary
messages using the key counts. Hint. Both counts have the same normal form.
Solution. Rewrite each side to one using uniformity. This proof assumes
a single use with an independent, uniformly sampled key.
-/
theorem equal_ciphertext_counts (left right ciphertext : Bool) :
    (matchingKeys left ciphertext).length = (matchingKeys right ciphertext).length := by
  rw [matchingKeys_length, matchingKeys_length]

/-!
## 3. Correctness of signature verification

A signing interface returns a signature for a message. The verification
predicate relates a message to a proposed signature under a fixed key.
The minimal correctness property says genuine outputs satisfy that
predicate. Applications check additional conditions, such as a message
format or an application-specific purpose. We express that policy as a
conjunction.
-/
structure SigningInterface (M S : Type) where
  sign : M → S
  verify : M → S → Prop
  verifies_signed : ∀ message, verify message (sign message)

def authorized {M S : Type} (signer : SigningInterface M S)
    (policy : M → Prop) (message : M) (signature : S) : Prop :=
  policy message ∧ signer.verify message signature

/-!
**C9.3.1. Authorized genuine output.** A genuine signature on a message
allowed by policy satisfies both conjuncts. The first is a premise and
the second is the signer’s correctness field. No signing algorithm or
inference about who controls a key is required for this implication.
-/
theorem authorized_signed {M S : Type} (signer : SigningInterface M S)
    (policy : M → Prop) (message : M) (allowed : policy message) :
    authorized signer policy message (signer.sign message) :=
  ⟨allowed, signer.verifies_signed message⟩

/-!
**Exercise C9.3.E1.** A review narrows the allowed messages. Prove an
acceptance under the narrowed policy also passes the original policy.
Hint. Only the policy conjunct changes. Solution. Apply the implication
from the new policy to the old one and keep the verification evidence.
-/
theorem authorized_of_stricter_policy {M S : Type} (signer : SigningInterface M S)
    (strict policy : M → Prop) (implies : ∀ m, strict m → policy m)
    (message : M) (signature : S)
    (accepted : authorized signer strict message signature) :
    authorized signer policy message signature :=
  ⟨implies message accepted.1, accepted.2⟩

/-!
## 4. Exact simulation of finite transcripts

An observation may disclose a transcript, such as a challenge and a reply.
An exact simulator for a finite model can map each honest random seed to a
simulated seed with the same observation. A bijection of seed spaces then
preserves the size of every observation fiber, the set of seeds producing
that observation. If the seed spaces are finite and chosen uniformly, those
matching fiber sizes give matching probabilities.

The structure below records both inverse laws so either experiment can
be used as the starting point. The proof constructs a correspondence
for a chosen observation rather than assuming it.
-/
structure ExactSimulation (R S T : Type) where
  honest : R → T
  simulated : S → T
  forward : R → S
  backward : S → R
  leftInverse : ∀ r, backward (forward r) = r
  rightInverse : ∀ s, forward (backward s) = s
  preserves : ∀ r, simulated (forward r) = honest r

/-!
**C9.4.1. Reverse observation equality.** Apply forward preservation to
the honest seed obtained from the simulated seed. The right inverse law
then identifies the simulated seed on the left. Reverse the resulting
equality to match the statement.
-/
theorem ExactSimulation.preserves_backward {R S T : Type}
    (model : ExactSimulation R S T) (s : S) :
    model.honest (model.backward s) = model.simulated s := by
  have same := model.preserves (model.backward s)
  rw [model.rightInverse] at same
  exact same.symm

/-!
**C9.4.2. Fiber correspondence.** Restrict both seed maps to seeds that
produce T₀. Forward preservation shows that the image of an honest seed
still produces T₀. Reverse observation equality gives the converse.
The two inverse laws restrict to these maps. Lean uses subtypes to pair a
seed with its membership proof, and subtype extensionality to show that
equal underlying seeds represent equal fiber elements.
-/
theorem ExactSimulation.fiber_bijection {R S T : Type}
    (model : ExactSimulation R S T) (observation : T) :
    ∃ (f : {r // model.honest r = observation} → {s // model.simulated s = observation})
      (g : {s // model.simulated s = observation} → {r // model.honest r = observation}),
      (∀ r, g (f r) = r) ∧ (∀ s, f (g s) = s) := by
  refine ⟨fun r => ⟨model.forward r.val, (model.preserves r.val).trans r.property⟩,
    fun s => ⟨model.backward s.val, (model.preserves_backward s.val).trans s.property⟩,
    ?_, ?_⟩
  · intro r
    exact Subtype.ext (model.leftInverse r.val)
  · intro s
    exact Subtype.ext (model.rightInverse s.val)

/-!
**Exercise C9.4.E1.** Construct an exact simulation for an observation that
returns its seed bit. Hint. Keep both seed maps equal to the identity.
Solution. Both compositions reduce to the identity and the two
observations are definitionally equal. This is a minimal example of the
matching argument.
-/
def bitSimulation : ExactSimulation Bool Bool Bool where
  honest := id
  simulated := id
  forward := id
  backward := id
  leftInverse _ := rfl
  rightInverse _ := rfl
  preserves _ := rfl

/-!
## 5. Acceptance and freshness in a protocol

For the final model, the receiver keeps a predicate identifying values
already seen. A verification result and a fresh value are the two
requirements for acceptance. Recording a value extends the set of seen
values by adjoining one element. This model describes a single sequential
state transition. A concurrent implementation must make the freshness
check and recording part of the same atomic operation.
-/
def Accepts {N : Type} (seen : N → Prop) (value : N) (valid : Prop) : Prop :=
  valid ∧ ¬ seen value

def record {N : Type} (seen : N → Prop) (value : N) (candidate : N) : Prop :=
  candidate = value ∨ seen candidate

/-!
**C9.5.1. Previously seen values stay seen.** If a candidate belonged
to the old state, it belongs to the extended state via the right
disjunct. This monotonicity lets a longer sequence retain the guarantee
of a single step.
-/
theorem seen_after_record {N : Type} (seen : N → Prop) (value candidate : N)
    (wasSeen : seen candidate) : record seen value candidate :=
  Or.inr wasSeen

/-!
**C9.5.2. Rejection after recording.** In the new state, the inserted
value is seen by the left disjunct and reflexivity. An acceptance would
assert the negation of this fact. Apply that negation to the membership
proof to derive a contradiction.
-/
theorem rejects_recorded {N : Type} (seen : N → Prop) (value : N) (valid : Prop) :
    ¬ Accepts (record seen value) value valid := by
  intro accepted
  exact accepted.2 (Or.inl rfl)

/-!
**Exercise C9.5.E1.** Prove that recording one value leaves a distinct,
previously fresh candidate fresh. Hint. Eliminate the two disjuncts of
membership in the new state. Solution. The left disjunct contradicts
distinctness and the right contradicts prior freshness.
-/
theorem fresh_after_record_other {N : Type} (seen : N → Prop) (value candidate : N)
    (different : candidate ≠ value) (fresh : ¬ seen candidate) :
    ¬ record seen value candidate := by
  intro membership
  rcases membership with equal | wasSeen
  · exact different equal
  · exact fresh wasSeen

/-!
The conclusions in these chapters are reusable at different boundaries.
Reversibility establishes value recovery. A finite observation model
specifies exactly what distributions are compared. A verifier exposes
a predicate for application policies to combine with context and state.
When reading a larger verification proof, identify where each of those
conclusions is used and which assumptions justify its application.
-/


/-!
## 6. Key-encapsulation correctness

A key-encapsulation mechanism establishes shared key material.
Encapsulation returns a ciphertext and a key. The recipient uses a
corresponding private context to decapsulate. NIST FIPS 203 specifies
ML-KEM. NIST SP 800-227 describes KEM properties and applications.
The interface below captures an abstract correctness property for
honestly generated inputs, with a matching key context already fixed.
The input to encapsulation represents randomness supplied by the caller.

References. [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) and
[NIST SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final).
The FIPS 203 publication page also records a pending correction.
-/
structure EncapsulationInterface (R C K : Type) where
  encapsulate : R → C × K
  decapsulate : C → K
  agrees : ∀ coins, decapsulate (encapsulate coins).1 = (encapsulate coins).2

/-!
**C9.6.1. Agreement survives shared deterministic processing.** If the
sender and recipient apply the same deterministic function to identical
key material, the derived values are identical. Apply that function
to the correctness equality. This statement concerns functional
agreement in the abstract model.
-/
theorem derive_agrees {R C K D : Type} (kem : EncapsulationInterface R C K)
    (derive : K → D) (coins : R) :
    derive (kem.decapsulate (kem.encapsulate coins).1) =
      derive (kem.encapsulate coins).2 :=
  congrArg derive (kem.agrees coins)

/-!
**Exercise C9.6.E1.** Suppose each party computes two outputs from the
shared input. Can the two pairs be proved equal at once? Solution.
Use the previous theorem with the function returning the pair.
-/
theorem two_derivations_agree {R C K D E : Type} (kem : EncapsulationInterface R C K)
    (first : K → D) (second : K → E) (coins : R) :
    (first (kem.decapsulate (kem.encapsulate coins).1),
      second (kem.decapsulate (kem.encapsulate coins).1)) =
    (first (kem.encapsulate coins).2, second (kem.encapsulate coins).2) :=
  derive_agrees kem (fun key => (first key, second key)) coins

end MathBooks.Cryptography
