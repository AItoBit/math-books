import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false
set_option maxHeartbeats 8000000

namespace P19

/-!
# Modern Coding Theory

Research study draft · 2026

Error-correcting codes add redundancy to messages so that a receiver
can recover information after some symbols are corrupted. This
chapter sequence develops a concrete binary Hamming code of length
seven. General coding bounds and asymptotic constructions remain
outside the present draft.
-/

/-!
# 1. Binary addition

Binary addition is exclusive or. In particular, adding a bit to itself
gives zero. These identities let repeated terms cancel in parity checks.

Exercise 1. Adding true to true yields false.
-/
def bx : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

theorem bx_self (a : Bool) : bx a a = false := by cases a <;> decide
theorem bx_zero (a : Bool) : bx a false = a := by cases a <;> decide
theorem bx_comm (a b : Bool) : bx a b = bx b a := by
  cases a <;> cases b <;> decide
theorem bx_assoc (a b c : Bool) : bx (bx a b) c = bx a (bx b c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem exercise_bit : bx true true = false := by decide

/-!
# 2. Words and coordinates

The seven positions are numbered from one to seven in the text.
A structure keeps the positions explicit. A message contains four
information bits, which will occupy positions three, five, six and seven.

Exercise 2. The third coordinate of a message is retained in position six.
-/
structure Word where
  w1 : Bool
  w2 : Bool
  w3 : Bool
  w4 : Bool
  w5 : Bool
  w6 : Bool
  w7 : Bool
  deriving DecidableEq, Repr

structure Message where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def encode (m : Message) : Word :=
  ⟨bx (bx m.a m.b) m.d, bx (bx m.a m.c) m.d, m.a,
   bx (bx m.b m.c) m.d, m.b, m.c, m.d⟩

def extract (w : Word) : Message := ⟨w.w3, w.w5, w.w6, w.w7⟩

theorem extract_encode (m : Message) : extract (encode m) = m := by
  cases m
  rfl

theorem encode_injective (a b : Message) (h : encode a = encode b) : a = b := by
  have e := congrArg extract h
  simpa only [extract_encode] using e

theorem exercise_coordinate (m : Message) : (encode m).w6 = m.c := rfl

/-!
# 3. Parity checks

Three checks correspond to the three binary digits of a position
number. A valid codeword has zero syndrome. The syndrome records
which checks failed.

Exercise 3. The all-zero word passes all three checks.
-/
def syndrome (w : Word) : Bool × Bool × Bool :=
  (bx (bx w.w1 w.w3) (bx w.w5 w.w7),
   bx (bx w.w2 w.w3) (bx w.w6 w.w7),
   bx (bx w.w4 w.w5) (bx w.w6 w.w7))

def Valid (w : Word) : Prop := syndrome w = (false, false, false)

theorem encoded_valid (m : Message) : Valid (encode m) := by
  unfold Valid
  cases m with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem exercise_zero : Valid ⟨false, false, false, false, false, false, false⟩ := by
  unfold Valid
  decide

/-!
# 4. A single error

A position names the bit that was changed. Flipping twice restores
the original word. The type lists the seven possible positions.

Exercise 4. Flipping position three twice changes nothing.
-/
inductive Position where
  | p1 | p2 | p3 | p4 | p5 | p6 | p7
  deriving DecidableEq, Repr

def flip (w : Word) : Position → Word
  | .p1 => { w with w1 := !w.w1 }
  | .p2 => { w with w2 := !w.w2 }
  | .p3 => { w with w3 := !w.w3 }
  | .p4 => { w with w4 := !w.w4 }
  | .p5 => { w with w5 := !w.w5 }
  | .p6 => { w with w6 := !w.w6 }
  | .p7 => { w with w7 := !w.w7 }

theorem flip_twice (w : Word) (p : Position) : flip (flip w p) p = w := by
  cases p <;> cases w <;> simp [flip]

theorem exercise_flip (w : Word) : flip (flip w .p3) .p3 = w :=
  flip_twice w .p3

/-!
# 5. Reading a syndrome

For a single error, the syndrome is the binary representation of
the changed position. The decoder uses this lookup table to choose
a bit to flip. A zero syndrome leaves the word unchanged.

Exercise 5. The syndrome (true, true, false) identifies position three.
-/
def locate : Bool × Bool × Bool → Option Position
  | (false, false, false) => none
  | (true, false, false) => some .p1
  | (false, true, false) => some .p2
  | (true, true, false) => some .p3
  | (false, false, true) => some .p4
  | (true, false, true) => some .p5
  | (false, true, true) => some .p6
  | (true, true, true) => some .p7

def correct (w : Word) : Word :=
  match locate (syndrome w) with
  | none => w
  | some p => flip w p

theorem exercise_locate : locate (true, true, false) = some .p3 := rfl

/-!
# 6. The correction theorem

Each of the sixteen messages and seven possible error positions
is covered by finite case analysis. The check is exhaustive for
this specific code.

Exercise 6. Recover the message after a change in position five.
-/
theorem correct_single (m : Message) (p : Position) :
    correct (flip (encode m) p) = encode m := by
  cases m with
  | mk a b c d =>
    cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem recover_single (m : Message) (p : Position) :
    extract (correct (flip (encode m) p)) = m := by
  rw [correct_single, extract_encode]

theorem exercise_recover (m : Message) :
    extract (correct (flip (encode m) .p5)) = m := recover_single m .p5

/-!
# 7. Correcting a clean word

A valid codeword already has zero syndrome, so correction preserves
it. This property follows directly from the definition of validity.

Exercise 7. A clean encoded message is unchanged by correction.
-/
theorem correct_valid (w : Word) (h : Valid w) : correct w = w := by
  change syndrome w = (false, false, false) at h
  simp [correct, h, locate]

theorem exercise_clean (m : Message) : correct (encode m) = encode m :=
  correct_valid _ (encoded_valid m)

/-!
# 8. Distinct messages

The encoder has a left inverse. Therefore distinct messages give
distinct codewords. Four binary information bits give sixteen
possible messages, each with a separate encoding.

Exercise 8. Two different messages cannot have the same encoding.
-/
theorem different_messages (a b : Message) (h : a ≠ b) : encode a ≠ encode b :=
  fun e => h (encode_injective a b e)

/-!
# 9. Limits of single-error correction

Two errors may produce a syndrome that points to a third position.
The decoder then changes that position and can produce a different
valid word. The example uses the zero message and errors in the first
two positions.

Exercise 9. The resulting word differs from the original codeword.
-/
def zeroMessage : Message := ⟨false, false, false, false⟩

theorem exercise_double_error :
    correct (flip (flip (encode zeroMessage) .p1) .p2) ≠ encode zeroMessage := by
  decide

theorem exercise_double_syndrome :
    syndrome (flip (flip (encode zeroMessage) .p1) .p2) = (true, true, false) := by
  decide

/-!
# 10. Detecting errors

A single flipped bit gives a nonzero syndrome. Thus the parity checks
can detect every single-bit error in an encoded word, independently
of whether correction is attempted.

Exercise 10. An error in position seven fails all three checks.
-/
theorem single_detected (m : Message) (p : Position) :
    ¬ Valid (flip (encode m) p) := by
  unfold Valid
  cases m with
  | mk a b c d =>
    cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem exercise_seven (m : Message) :
    ¬ Valid (flip (encode m) .p7) := single_detected m .p7

end P19
