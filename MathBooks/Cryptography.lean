import Std

namespace MathBooks.Cryptography

/-!
# Cryptography · Correctness, Security Models, and Protocol Interfaces

December 2026 · AItoBit Mathematics Series · Undergraduate

What claim does a cryptographic interface make, and what must its caller
prove to use that claim safely? This book develops that question through
one-bit finite probability, conceptual public-key interfaces, signed
application data, exact simulations, and protocol state. Each chapter
pairs written mathematics and exercises with checked declarations.

Prerequisites are functions, elementary finite probability, basic
propositional logic and the language of groups. Chapters 1–4 discuss
correctness and symmetric interfaces. Chapters 5–9 cover public-key
operations and transcript models. Chapters 10–11 connect those guarantees
to application state and standardized encapsulation interfaces.

The implementation models are functional contracts and defensive
application interfaces. An abstract proof applies to a concrete library
only after its behavior is shown to meet the model's assumptions.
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
**Exercise C9.1.E2.** Verify the round-trip property when two reversible
layers are composed. Solution. Decrypting runs the inner inverse after
the outer inverse. Apply the round-trip field of the composed structure.
-/
theorem composed_round_trip {M C W : Type} (inner : Reversible M C)
    (outer : Reversible C W) (m : M) :
    (inner.compose outer).decrypt ((inner.compose outer).encrypt m)=m :=
  (inner.compose outer).roundTrip m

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
**Exercise C9.2.E2.** Check the ciphertext for a false message and
a true key. Solution. Exclusive OR on these inputs evaluates to true.
-/
theorem pad_false_true : pad false true = true := rfl

/-!
## 3. Authenticated encryption and context

An application may authenticate information that remains outside the
ciphertext. Such information is called associated data. A receiver must
supply the same context to the authenticated open operation. Our
interface states that honest sealing and opening with identical context
recover the message. An application can add an authorization predicate
to require that the context denotes an operation the recipient permits.
-/
structure ContextCipher (A M C : Type) where
  sealMessage : A → M → C
  openMessage : A → C → Option M
  correct : ∀ a m, openMessage a (sealMessage a m) = some m

def guardedOpen {A M C : Type} (cipher : ContextCipher A M C)
    (allowed : A → Bool) (context : A) (payload : C) : Option M :=
  if allowed context then cipher.openMessage context payload else none

/-!
**Exercise 3A.** Show an honestly sealed message opens when context
policy passes. Solution. Use the true branch of the policy check and
then apply the cipher's round-trip equation with that same context.
-/
theorem guarded_round_trip {A M C : Type} (cipher : ContextCipher A M C)
    (allowed : A → Bool) (a : A) (m : M) (permit : allowed a = true) :
    guardedOpen cipher allowed a (cipher.sealMessage a m)=some m := by
  simp [guardedOpen,permit,cipher.correct]

/-!
**Exercise 3B.** Show rejection when the context policy fails.
Solution. The false branch is none for every payload.
-/
theorem guarded_context_rejection {A M C : Type} (cipher : ContextCipher A M C)
    (allowed : A → Bool) (a : A) (payload : C) (deny : allowed a = false) :
    guardedOpen cipher allowed a payload=none := by
  simp [guardedOpen,deny]

/-!
## 4. Message authentication and application purpose

A fixed-key authentication interface produces a tag and verifies it
against a message. An application can bind a purpose to that message
before tagging. This is a way to make the application-level inputs
distinct. In this chapter the purpose and the body are a typed pair.
Uniformly encoding this pair into bytes is then an implementation
obligation, separate from the functional tag correctness promise.
-/
structure TagInterface (M T : Type) where
  tag : M → T
  verifies : M → T → Prop
  correct : ∀ m, verifies m (tag m)

def authenticateFor {P M T : Type} (mac : TagInterface (P × M) T)
    (purpose : P) (message : M) : T := mac.tag (purpose,message)

/-!
**Exercise 4A.** Verify a tag made for a designated purpose and message.
Solution. The pair is an ordinary input to the authentication interface,
so its correctness field applies immediately.
-/
theorem verifies_purpose_tag {P M T : Type} (mac : TagInterface (P × M) T)
    (purpose : P) (message : M) :
    mac.verifies (purpose,message) (authenticateFor mac purpose message) :=
  mac.correct (purpose,message)

/-!
**Exercise 4B.** Once purpose and message have been paired, prove
equality of two inputs forces equality of the purposes.
Solution. Apply the first projection to the equality of pairs.
-/
theorem paired_purpose_bound {P M : Type} {a b : P} {x y : M}
    (same : (a,x)=(b,y)) : a=b := congrArg Prod.fst same

/-!
## 5. Public-key encryption as a correctness contract

A public-key encryption system exposes an operation for encryption and
keeps the inverse operation tied to the corresponding private key. The
public entry point may use randomness. A functional specification
requires every valid encryption using a matching context to decode to its
message. Here the matching context is fixed in the structure. This is a
small integration model for schemes exposed by an established library.
-/
structure PublicEncryption (R M C : Type) where
  encrypt : R → M → C
  decrypt : C → Option M
  correct : ∀ r m, decrypt (encrypt r m) = some m

/-!
**Exercise 5A.** Show that two valid encryptions of the same input can
be used interchangeably when the application only reads the decrypted
message. Solution. Rewrite both decryptions to some of that message.
-/
theorem public_decryption_agreement {R M C : Type} (scheme : PublicEncryption R M C)
    (r₁ r₂ : R) (m : M) :
    scheme.decrypt (scheme.encrypt r₁ m) = scheme.decrypt (scheme.encrypt r₂ m) := by
  rw [scheme.correct,scheme.correct]

/-!
**Exercise 5B.** Show the decoder returns the same application value
when both sides apply a fixed postprocessing map to the recovered message.
Solution. First use the correctness equation and then map over some.
-/
theorem public_decryption_postmap {R M C W : Type} (scheme : PublicEncryption R M C)
    (f : M → W) (r : R) (m : M) :
    (scheme.decrypt (scheme.encrypt r m)).map f = some (f m) := by
  rw [scheme.correct]
  rfl

/-!
## 6. Key agreement as commuting actions

Functional agreement means two prescribed computations arrive at the
same shared value. A useful abstract model has a base value and actions
chosen independently by the parties. If the actions commute, applying
both to the base gives the same result in either order. The model captures
an algebraic correctness argument for Diffie–Hellman-style interfaces.
It does not specify their computational security assumptions.
-/
structure AgreementAction (S V : Type) where
  base : V
  act : S → V → V
  commute : ∀ a b v, act a (act b v) = act b (act a v)

/-!
**Exercise 6A.** Verify the agreement with shared base.
Solution. Apply the commuting law to that base.
-/
theorem commuting_share_agreement {S V : Type} (model : AgreementAction S V) (a b : S) :
    model.act a (model.act b model.base)=model.act b (model.act a model.base) :=
  model.commute a b model.base

/-!
**Exercise 6B.** Both parties apply the same deterministic encoding
to the agreed value. Prove their encoded values agree.
Solution. Apply congruence of the encoding function to agreement.
-/
theorem agreement_encoding {S V W : Type} (model : AgreementAction S V)
    (encode : V → W) (a b : S) :
    encode (model.act a (model.act b model.base)) =
      encode (model.act b (model.act a model.base)) :=
  congrArg encode (commuting_share_agreement model a b)

/-!
## 7. Validated elements and serialization

Cryptographic libraries often receive bytes from a communication
boundary and return typed objects only after parsing and validation.
For a group-element API, a typed point can be encoded for transport.
Its decoder can be partial, using an option type to make malformed
inputs explicit. A correctness contract requires that genuine encodings
round-trip. Any security property of a concrete point implementation
is a separate obligation of its verified library.
-/
structure ValidatedEncoding (P B : Type) where
  encode : P → B
  parse : B → Option P
  roundTrip : ∀ p, parse (encode p) = some p

/-!
**Exercise 7A.** Show genuine encodings of two different typed
points cannot be equal. Solution. Apply the parser to the assumed
equality, then use the two round trips and injectivity of some.
-/
theorem validated_encoding_injective {P B : Type} (codec : ValidatedEncoding P B)
    {p q : P} (same : codec.encode p=codec.encode q) : p=q := by
  have parsed := congrArg codec.parse same
  rw [codec.roundTrip,codec.roundTrip] at parsed
  exact Option.some.inj parsed

/-!
**Exercise 7B.** Parse a genuine encoding, then encode the parsed
value again. Solution. The round-trip equation makes the parse
some of the original point, so mapping the encoder returns the
original bytes in some.
-/
theorem reencode_valid_point {P B : Type} (codec : ValidatedEncoding P B) (p : P) :
    (codec.parse (codec.encode p)).map codec.encode = some (codec.encode p) := by
  rw [codec.roundTrip]
  rfl

/-!
## 8. Correctness of signature verification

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
**C9.8.1. Authorized genuine output.** A genuine signature on a message
allowed by policy satisfies both conjuncts. The first is a premise and
the second is the signer’s correctness field. No signing algorithm or
inference about who controls a key is required for this implication.
-/
theorem authorized_signed {M S : Type} (signer : SigningInterface M S)
    (policy : M → Prop) (message : M) (allowed : policy message) :
    authorized signer policy message (signer.sign message) :=
  ⟨allowed, signer.verifies_signed message⟩

/-!
**Exercise C9.8.E1.** A review narrows the allowed messages. Prove an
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
**Exercise C9.8.E2.** Recover the signature-verification component
from an authorized outcome. Solution. Take the second conjunct.
-/
theorem verifies_if_authorized {M S : Type} (signer : SigningInterface M S)
    (policy : M → Prop) (m : M) (s : S) (h : authorized signer policy m s) :
    signer.verify m s := h.2

/-!
## 9. Exact simulation of finite transcripts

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
**C9.9.1. Reverse observation equality.** Apply forward preservation to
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
**C9.9.2. Fiber correspondence.** Restrict both seed maps to seeds that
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
**Exercise C9.9.E1.** Construct an exact simulation for an observation that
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
**Exercise C9.9.E2.** Show that the identity simulator always
produces the same transcript as the original bit observation.
Solution. Both functions are the identity in this example.
-/
theorem bit_simulation_observation (bit : Bool) :
    bitSimulation.honest bit = bitSimulation.simulated bit := rfl

/-!
## 10. Acceptance and freshness in a protocol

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
**C9.10.1. Previously seen values stay seen.** If a candidate belonged
to the old state, it belongs to the extended state via the right
disjunct. This monotonicity lets a longer sequence retain the guarantee
of a single step.
-/
theorem seen_after_record {N : Type} (seen : N → Prop) (value candidate : N)
    (wasSeen : seen candidate) : record seen value candidate :=
  Or.inr wasSeen

/-!
**C9.10.2. Rejection after recording.** In the new state, the inserted
value is seen by the left disjunct and reflexivity. An acceptance would
assert the negation of this fact. Apply that negation to the membership
proof to derive a contradiction.
-/
theorem rejects_recorded {N : Type} (seen : N → Prop) (value : N) (valid : Prop) :
    ¬ Accepts (record seen value) value valid := by
  intro accepted
  exact accepted.2 (Or.inl rfl)

/-!
**Exercise C9.10.E1.** Prove that recording one value leaves a distinct,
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
**Exercise C9.10.E2.** Show that a verified operation can be
accepted when its value is fresh. Solution. Pair the verification
fact with the assumption of freshness.
-/
theorem accepts_fresh_verified {N : Type} (seen : N → Prop) (n : N)
    (valid : Prop) (verification : valid) (fresh : ¬seen n) :
    Accepts seen n valid := ⟨verification,fresh⟩

/-!
## 11. Key-encapsulation correctness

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
**C9.11.1. Agreement survives shared deterministic processing.** If the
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
**Exercise C9.11.E1.** Suppose each party computes two outputs from the
shared input. Can the two pairs be proved equal at once? Solution.
Use the previous theorem with the function returning the pair.
-/
theorem two_derivations_agree {R C K D E : Type} (kem : EncapsulationInterface R C K)
    (first : K → D) (second : K → E) (coins : R) :
    (first (kem.decapsulate (kem.encapsulate coins).1),
      second (kem.decapsulate (kem.encapsulate coins).1)) =
    (first (kem.encapsulate coins).2, second (kem.encapsulate coins).2) :=
  derive_agrees kem (fun key => (first key, second key)) coins


/-!
**Exercise C9.11.E2.** Specialize agreement to a derivation that
returns its input unchanged. Solution. The statement reduces to
the key agreement field of the encapsulation interface.
-/
theorem encapsulated_key_agreement {R C K : Type} (kem : EncapsulationInterface R C K)
    (coins : R) :
    kem.decapsulate (kem.encapsulate coins).1=(kem.encapsulate coins).2 :=
  kem.agrees coins

/-!
## Further study

For a security model and engineering usage guidance, consult the
specification and validation documentation of the selected library and
the governing protocol. NIST's [key encapsulation guidance](https://csrc.nist.gov/pubs/sp/800/227/final)
describes the role of encapsulation in secure communications. The checked
chapters here are interface, correctness, and finite-model exercises.
-/

end MathBooks.Cryptography
