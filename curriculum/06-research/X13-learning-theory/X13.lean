import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Mathematics and Machine Learning

What can a learning rule guarantee?

AItoBit Mathematics Series · Research · X13 · Working edition

# Preface

A collection of candidate programs sits on your desk. You can execute every program on every training example. The programs agree on all the answers you know. Which one should you keep? A familiar response is to ask for a loss function. We will often pause one step earlier. What information could possibly distinguish the candidates, and what would count as evidence that a proposed answer works?

The same questions arise when a neural network reads a graph, when a model searches a long prompt for a fact and when a theorem prover asks a trained system to choose a premise. The objects being compared change. So does the price of confusing them. A wrong classification costs a mistake. An invalid inference might invalidate a whole library. Each chapter starts with a decision and develops a precise guarantee or a counterexample that bears on it.

This book has two kinds of readers in mind. A student of machine learning should be able to follow the arguments with pencil and paper and use the code to interrogate the hypotheses. A student of formal mathematics should be able to see why a change in the statement, such as moving a quantifier past a choice of predictor, can change the scientific question. At several points a proof that looks like routine algebra leads us to a better way to specify an algorithm.

## Where to begin

The catalogue prerequisites are F24, Large-Scale Formalization, C12, Mathematics of Machine Learning, and D7, Extremal Combinatorics. Familiarity with induction, finite sums, linear maps, elementary probability and the distinction between a proposition and a Boolean test will be useful. No prior experience with graph networks or proof-generating language models is assumed.

For a first seminar on prediction, read Chapters 1–8, then 33 and 34. Keep separate the coordinates of a Boolean word, the order in which a learner encounters challenges, and the independent draws used in a sampling experiment. Bring a family of four or five rules to the seminar and represent it in each of the three ways.

For a course organized around optimization, begin with Chapters 9–16. Chapter 28 applies the idea of an update to the interpretation of a prompt. Chapters 37 and 38 return to the same vector library for mixtures of predictors. Compare the representation used to store a predictor with the object on which its loss is measured.

For an architecture seminar start at Chapter 17. In Chapters 17–24 inspect the six-vertex examples before reading the general arguments. In Chapters 25–28 ask which quantities are available when deciding whether to remove a token. Chapters 35 and 36 give a different view of a comparison between collections of observations, this time through the cost of moving mass.

For a seminar on automated reasoning, start at Chapter 29 and read through Chapter 32. Then return to Chapters 5–8. Treat the remaining candidates after a failed test as an object worth studying in its own right. The closing seminar notes offer research directions for each of these routes.

## How to read an argument

An ordinary proof explains the construction and its decisive step. The green Lean line gives the names of the declarations checking that argument. There may be several, since establishing that a representation has the promised meaning can require more work than the estimate that follows it. Some supporting declarations precede the prose argument that uses them. The declaration index and proof coverage table in the source package link the two directions. Exercises have hints, solutions and their own entries in the same map.

The source is executable Lean 4 with Verso documentation. In a declaration read the variables and assumptions up to the final colon before studying the proof. In particular, a type parameter represents a choice open to the caller. A list may contain repetitions. An implicit variable in braces is inferred from context. A proposition to the left of an implication must be supplied before the result applies. A function taking a proof as input is a useful way of recording where a certificate is required.

The scripts use induction to expose smaller problems, rewriting to change representations, and arithmetic automation to close consequences of explicit identities and inequalities. Finite tests marked by the decision tactic reduce a proposition using its decision procedure. The choice of tactic does not expand the scope of the conclusion. To understand the difference between a witness and a universal argument, compare the computation on two small graphs in Chapter 22 with the quantification over update functions in Chapter 19.

## Scope of the checks

Every numbered proof and worked solution in this edition has a Lean counterpart. Our objects include arbitrary types, functions, finite histories, natural counts and exact rational parameters. Statements over rational arithmetic do not supply error estimates for floating-point hardware. A universal quantifier over networks refers to the architecture just defined. An existence result need not give an efficient search procedure.

The mathematical specification remains a human responsibility. In reviewing a chapter, compare the binders in the theorem with the hypotheses in the text. Try changing the order of a choice and a test. Check whether equality up to permutation is appropriate. Ask which information would still be available at prediction time. These are ways to challenge a statement even after every line of its proof has been accepted.

Bracketed keys lead to the source guide. It contains research papers and preprints for comparison. Their empirical reports, broader settings and conjectures are outside the formal claims made here. The closing seminar proposals are invitations to investigate, with no assumed answers.
-/

/-!
# 1. Counting what the learner can distinguish
-/

namespace X13.Online

/-!
Two prediction rules agree on every case in a training set. The first consults a short list of exceptions. The second has thousands of parameters. If our question concerns which labels the rules can produce on those particular cases, the descriptions of the rules tell us very little. The observation that matters is a word of bits, one per case in a specified order.

This part develops two ways of questioning a class of rules. We first fix a sequence of cases and study the possible words. Later we allow the choice of a new case to depend on the preceding answers. The first setting leads to a counting theorem. The second leads to a strategy for making few mistakes. We will keep the combinatorics finite, with no distribution on the cases and no assumptions about how expensive it is to evaluate a rule.

For historical motivation, Sauer \[A-Sauer\] asks how many different subsets a family can induce on a finite ground set. Read membership in a subset as a positive label. In statistical learning one often calls the resulting family a trace, and its members dichotomies. Our first task is to make the object being counted unambiguous. A laboratory might record the same labeling many times. For trace size we count it only once.

## Words and sections

Write $`B_n` for words of length $`n` over the alphabet of false and true, also denoted by $`0` and $`1`. The empty word has length zero. A nonempty word is a first bit followed by a shorter word. We represent a family $`F` by its Boolean membership test on $`B_n`. This choice avoids the need to merge lists of words or compare whole algorithms for equality. It also permits a family to be specified by a formula without first listing its members.

For $`F` on $`B_{n+1}` let $`F_b` denote the section with first bit fixed to $`b`. It is a family on $`B_n`. We count by adding the sizes of the sections, with a single membership test at length zero. The recursive equations below are our definition of cardinality. We will use the same equations in every dimension, including the zero-dimensional case where the only question is whether the empty word is present.
-/

inductive Word : Nat → Type where
  | stop : Word 0
  | put {n : Nat} : Bool → Word n → Word (n+1)
deriving DecidableEq

abbrev Family (n : Nat) := Word n → Bool

variable {n : Nat}

def side (f : Family (n+1)) (b : Bool) : Family n :=
  fun w => f (.put b w)

def count : {n : Nat} → Family n → Nat
  | 0, f => if f .stop then 1 else 0
  | _+1, f => count (side f false) +
              count (side f true)

def included (f g : Family n) : Prop :=
  ∀ w, f w = true → g w = true

def cup (f g : Family n) : Family n :=
  fun w => f w || g w

def cap (f g : Family n) : Family n :=
  fun w => f w && g w

/-!
*Lemma 1.1.* If $`F` is included in $`G`, then each section of $`F` is included in the corresponding section of $`G`, and $`|F|\le |G|`.

*Proof.* Test inclusion on the word obtained by restoring the leading bit. For the size claim induct on word length. At zero an accepted empty word has to be accepted by the larger family. Otherwise the left count is zero. At positive length apply the induction hypothesis separately to both section inclusions and add the inequalities.

*Lean.* sideInc, countInc.
-/

theorem sideInc {f g : Family (n+1)}
    (h : included f g) (b : Bool) :
    included (side f b) (side g b) := by
  intro w hw
  exact h (.put b w) hw

theorem countInc {f g : Family n}
    (h : included f g) : count f ≤ count g := by
  induction n with
  | zero =>
    specialize h .stop
    simp only [count]
    split <;> split <;> grind
  | succ n ih =>
    rw [count, count]
    exact Nat.add_le_add (ih (sideInc h false))
      (ih (sideInc h true))

/-!
*Proposition 1.2.* For families on the same words,

$$`|F\cup G|+|F\cap G|=|F|+|G|.`

*Proof.* At length zero evaluate the two membership bits of the empty word. For two negative answers both totals are zero. A single positive answer contributes one to the union alone. Two positive answers contribute one to each term on the left. At the next length, taking a section commutes with each Boolean operation by its definition. Apply the shorter identity at each bit and regroup the four counts.

*Lean.* sideCup, sideCap, countBalance.
-/

theorem sideCup (f g : Family (n+1)) (b : Bool) :
    side (cup f g) b = cup (side f b) (side g b) :=
  rfl

theorem sideCap (f g : Family (n+1)) (b : Bool) :
    side (cap f g) b = cap (side f b) (side g b) :=
  rfl

theorem countBalance (f g : Family n) :
    count (cup f g) + count (cap f g) =
      count f + count g := by
  induction n with
  | zero =>
    simp only [count, cup, cap]
    by_cases h : f .stop = true <;>
      by_cases k : g .stop = true <;> simp_all
  | succ n ih =>
    have h := ih (side f false) (side g false)
    have k := ih (side f true) (side g true)
    simp only [count, sideCup, sideCap]
    omega

/-!
## Removing an observation

When the first observation is omitted we retain each suffix that has at least one extension. It is useful to record separately the suffixes for which either first answer would have been possible. Call the two families the projection and the double extensions. A scientist who sees only the projection has lost the information about which answers could have been reversed.

*Theorem 1.3.* The full size equals the projected size plus the number of double extensions. It lies between the projected size and twice that size.

*Proof.* Apply Proposition 1.2 to the two sections and use the count equation. Membership in both sections implies membership in their union, so Lemma 1.1 bounds the additional count by the projected size. Its nonnegativity gives the other inequality.

*Lean.* bothInside, splitCount, projectionBounds.
-/

def project (f : Family (n+1)) : Family n :=
  cup (side f false) (side f true)

def both (f : Family (n+1)) : Family n :=
  cap (side f false) (side f true)

theorem bothInside (f : Family (n+1)) :
    included (both f) (project f) := by
  intro w hw
  simp [both, cap] at hw
  simp [project, cup, hw]

theorem splitCount (f : Family (n+1)) :
    count (project f) + count (both f) = count f :=
  countBalance (side f false) (side f true)

theorem projectionBounds (f : Family (n+1)) :
    count (project f) ≤ count f ∧
      count f ≤ 2 * count (project f) := by
  have h := countInc (bothInside f)
  have k := splitCount f
  omega

/-!
The bounds address a fixed list of observations. They make no claim about how to find an informative next case. For instance, choosing a useful case might require knowing how a family behaves on points outside the list. We will need an explicit order of quantifiers to address such questions.

*Figure 1. Two extensions of one suffix.*

The suffix $`01` appears below each possible first bit. Follow it through the projection and the double-extension term of Theorem 1.3.

## Exercises

*Exercise 1.1.* Determine the size of the full family on $`n` bits. Deduce a universal upper bound for every family on those bits.

*Hint.* Identify the sections of the constant membership test.

*Solution 1.1.* The full family accepts the empty word, so its count starts at one. Both sections are the full family one dimension lower. Induction gives the sum $`2^n+2^n=2^{n+1}` at the next length. Every other membership test implies the constant positive answer. Lemma 1.1 therefore gives the same power as an upper bound.

*Lean.* countFull, wordBound.
-/

def full (n : Nat) : Family n := fun _ => true

theorem countFull (n : Nat) : count (full n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, Nat.pow_succ]
    change count (full n) + count (full n) = _
    omega

theorem wordBound (f : Family n) : count f ≤ 2^n := by
  rw [← countFull]
  exact countInc (fun _ _ => rfl)

/-!
*Exercise 1.2.* Show that a family has positive count exactly when some word passes its membership test. Then characterize equality at the lower end of Theorem 1.3 by a condition on individual suffixes.

*Hint.* A positive sum of two natural numbers has a positive summand.

*Solution 1.2.* At length zero the only possible witness is the empty word. For a positive count at length $`n+1`, choose a positive section, take its shorter witness and restore the bit. Conversely a witness belongs to one of the sections and makes that count positive by induction. The size identity now gives equality with the projected count precisely when the double extensions have zero count. By the witness criterion this means no suffix admits both extensions.

*Lean.* countPositive, projectionExact.
-/

theorem countPositive (f : Family n) :
    0 < count f ↔ ∃ w, f w = true := by
  induction n with
  | zero =>
    constructor
    · intro h
      refine ⟨.stop, ?_⟩
      rw [count] at h
      split at h <;> grind
    · rintro ⟨w, hw⟩
      cases w
      simp [count, hw]
  | succ n ih =>
    rw [count]
    constructor
    · intro h
      have a : 0 < count (side f false) ∨
          0 < count (side f true) := by omega
      rcases a with ha | ha
      · obtain ⟨w, hw⟩ := (ih _).mp ha
        exact ⟨.put false w, hw⟩
      · obtain ⟨w, hw⟩ := (ih _).mp ha
        exact ⟨.put true w, hw⟩
    · rintro ⟨w, hw⟩
      cases w with
      | put b w =>
        have a := (ih (side f b)).mpr ⟨w, hw⟩
        cases b <;> omega

theorem projectionExact (f : Family (n+1)) :
    count (project f) = count f ↔
      ¬ ∃ w, both f w = true := by
  rw [← countPositive]
  have h := splitCount f
  omega


/-!
# 2. A test for all labelings

Suppose a reviewer points to a subset of cases and assigns a desired answer to each of them. Can the learner find a member of its trace agreeing with those demands? A single failure rules out shattering of the subset. A single success tells us very little. We must ask about every assignment to those particular cases.

The distinction between selecting positions and assigning answers deserves its own notation. We encode both by words of length $`n`, but their roles differ. The first word $`m` is a mask. Its positive bits mark the positions selected by the reviewer. The second word $`y` is a proposed labeling of the entire list. Its entries outside the mask are irrelevant to the comparison. Keeping a full word for each argument lets the proof avoid a separate indexing convention for every subset.

## Agreement and realizability

Write $`A(m,y,w)` when the candidate $`w` agrees with $`y` at every selected position. At an empty word this condition makes no demands. At a nonempty word it requires equality of the first answers if the mask bit is positive, followed by agreement on the shorter words.

We call $`y` realizable on $`m` if there exists a member of $`F` agreeing with it there. The family shatters $`m` if every $`y` is realizable on $`m`. Notice the order of the universal and existential quantifiers. A witnessing member is allowed to change when the desired labels change. Neither definition requires that a search for witnesses be efficient.
-/

def agrees : {n : Nat} →
    Word n → Word n → Word n → Prop
  | 0, .stop, .stop, .stop => True
  | _+1, .put b m, .put c y, .put d w =>
    (b = true → c = d) ∧ agrees m y w

def realizes (f : Family n) (m y : Word n) : Prop :=
  ∃ w, f w = true ∧ agrees m y w

def shatters (f : Family n) (m : Word n) : Prop :=
  ∀ y, realizes f m y

/-!
*Lemma 2.1.* If the first mask bit is zero, realizability reduces to the projected family, regardless of the first desired label. If the bit is one and the desired label is $`c`, realizability reduces to the section $`F_c`.

*Proof.* In the first case strip the leading bit from a witness. Its suffix belongs to one of the sections, hence to their union, and still agrees with the requested tail. Conversely, a suffix in the union comes with at least one permissible leading bit. Choose that bit without consulting the desired answer at this unmarked position. In the second case the leading bit of a witness is forced to be $`c`. Removing it yields a witness in $`F_c`, and prefixing $`c` reverses the construction.

*Lean.* realizeSkip, realizeKeep.
-/

theorem realizeSkip (f : Family (n+1))
    (m y : Word n) (c : Bool) :
    realizes f (.put false m) (.put c y) ↔
      realizes (project f) m y := by
  constructor
  · rintro ⟨w, hw, ha⟩
    cases w with
    | put b w =>
      refine ⟨w, ?_, ha.2⟩
      cases b <;> simp [project, cup, side, hw]
  · rintro ⟨w, hw, ha⟩
    simp only [project, cup, Bool.or_eq_true] at hw
    rcases hw with h | h
    · exact ⟨.put false w, h, by simp [agrees, ha]⟩
    · exact ⟨.put true w, h, by simp [agrees, ha]⟩

theorem realizeKeep (f : Family (n+1))
    (m y : Word n) (c : Bool) :
    realizes f (.put true m) (.put c y) ↔
      realizes (side f c) m y := by
  constructor
  · rintro ⟨w, hw, ha⟩
    cases w with
    | put b w =>
      have h : c = b := ha.1 rfl
      subst b
      exact ⟨w, hw, ha.2⟩
  · rintro ⟨w, hw, ha⟩
    exact ⟨.put c w, hw, by simp [agrees, ha]⟩

/-!
## A recursive Boolean decision

The definition with quantifiers is convenient for interpretation. For computation we want another membership test, this time on masks. Call the resulting family the shadow $`S(F)`. In dimension zero it evaluates $`F` on the empty word. At the next length its two sections are defined by

$$`\begin{aligned} S(F)_0&=S(F_0\cup F_1),\\ S(F)_1&=S(F_0)\cap S(F_1). \end{aligned}`

In the second line the intersection is taken after the two recursive calls. Interchanging the order would require a common suffix for the two leading answers. We will examine that stronger requirement later. The present program tests exactly the quantifiers above.
-/

def shadow : {n : Nat} → Family n → Family n
  | 0, f => f
  | _+1, f => fun
    | .put false m => shadow (project f) m
    | .put true m =>
      cap (shadow (side f false)) (shadow (side f true)) m

/-!
*Theorem 2.2.* A mask belongs to the shadow if and only if it is shattered.

*Proof.* Induct on the common word length. The sole labeling in dimension zero has a witness exactly when the empty word belongs to the family. For an unmarked leading position, Lemma 2.1 identifies every realizability question with one on the projected family. To recover the shorter universal statement from the longer one, prefix any fixed label, say zero. Conversely remove the first label from each request.

For a marked position, prefixing each of the two possible bits gives the two universal statements for the corresponding sections. Conversely a request has one of those two leading labels, so use the matching statement and restore the bit. Apply induction to each shorter universal statement. Boolean intersection expresses the conjunction required at a marked position.

*Lean.* skipShadow, keepShadow, shadowCorrect.
-/

theorem skipShadow (f : Family (n+1)) :
    side (shadow f) false = shadow (project f) :=
  rfl

theorem keepShadow (f : Family (n+1)) :
    side (shadow f) true =
      cap (shadow (side f false)) (shadow (side f true)) :=
  rfl

theorem shadowCorrect (f : Family n) (m : Word n) :
    shadow f m = true ↔ shatters f m := by
  induction n with
  | zero =>
    cases m
    constructor
    · intro h y
      cases y
      exact ⟨.stop, h, trivial⟩
    · intro h
      obtain ⟨w, hw, _⟩ := h .stop
      cases w
      exact hw
  | succ n ih =>
    cases m with
    | put b m =>
      cases b
      · change shadow (project f) m = true ↔ _
        rw [ih]
        constructor
        · intro h y
          cases y with
          | put c y => exact (realizeSkip ..).mpr (h y)
        · intro h y
          exact (realizeSkip ..).mp (h (.put false y))
      · rw [shadow]
        simp only [cap, Bool.and_eq_true, ih]
        constructor
        · rintro ⟨h, k⟩ y
          cases y with
          | put c y =>
            rw [realizeKeep]
            cases c
            · exact h y
            · exact k y
        · intro h
          constructor
          · intro y
            exact (realizeKeep ..).mp (h (.put false y))
          · intro y
            exact (realizeKeep ..).mp (h (.put true y))

/-!
*Corollary 2.3.* Inclusion of trace families implies inclusion of their shadows.

*Proof.* Choose a mask accepted by the smaller shadow and an arbitrary requested labeling. By Theorem 2.2 obtain a witness. Inclusion transfers that same witness to the larger family without changing the agreement test. Apply the reverse direction of Theorem 2.2 to the resulting universal statement.

*Lean.* shadowInc.
-/

theorem shadowInc {f g : Family n}
    (h : included f g) :
    included (shadow f) (shadow g) := by
  intro m hm
  rw [shadowCorrect] at hm ⊢
  intro y
  obtain ⟨w, hw, ha⟩ := hm y
  exact ⟨w, h w hw, ha⟩

/-!
*Figure 2. Read a word through a mask.*

The dashed line marks the coordinate ignored in this example. Read the four right-hand labels as targets for the quantifier in Theorem 2.2.

## Exercises

*Exercise 2.1.* Characterize shattering the mask with no marked positions for an arbitrary family. Keep the empty family in the statement.

*Hint.* The empty mask is still a word of the prescribed length.

*Solution 2.1.* Build the blank mask by prefixing zeros. Induction on length shows that any two words agree on it, by discarding one unmarked bit at a time. A family member therefore witnesses every labeling. In the reverse direction ask for the blank labeling itself, which supplies at least one member. Exercise 1.2 translates this existence condition into a positive count.

*Lean.* blankAgreement, blankShattered.
-/

def blank : (n : Nat) → Word n
  | 0 => .stop
  | k+1 => .put false (blank k)

theorem blankAgreement (y w : Word n) :
    agrees (blank n) y w := by
  induction n with
  | zero => cases y; cases w; trivial
  | succ n ih =>
    cases y
    cases w
    simp [blank, agrees, ih]

theorem blankShattered (f : Family n) :
    shatters f (blank n) ↔ 0 < count f := by
  rw [countPositive]
  constructor
  · intro h
    obtain ⟨w, hw, _⟩ := h (blank n)
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩ y
    exact ⟨w, hw, blankAgreement y w⟩

/-!
*Exercise 2.2.* A family on two positions consists only of the two constant words. Does it shatter the first position? Can either suffix be extended by both answers?

*Hint.* Write membership as equality of the leading and trailing bits.

*Solution 2.2.* For either request on the first bit, repeat that bit in the suffix. This is a constant word, and the suffix is unmarked. In contrast a common suffix would have to equal both zero and one. The two sections have empty intersection. Thus shattering can use different witnesses for the unmarked bit.

*Lean.* constantShatters, noSharedSuffix.
-/

def constantPair : Family 2
  | .put a (.put b .stop) => a == b

theorem constantShatters :
    shatters constantPair (.put true (blank 1)) := by
  intro y
  cases y with
  | put c y =>
    refine ⟨.put c (.put c .stop), ?_, ?_⟩
    · simp [constantPair]
    · exact ⟨fun _ => rfl, blankAgreement _ _⟩

theorem noSharedSuffix (w : Word 1) :
    both constantPair w = false := by
  cases w with
  | put b w =>
    cases w
    cases b <;> rfl

/-!
# 3. A finite Sauer-Shelah bound

A fixed sample can have a vast number of possible labelings. We would like to control this number by a restriction that can be phrased entirely in terms of small subsets of the sample. The condition used here limits the size of a shattered mask. Our argument has two parts. First compare the original trace size to the number of its shattered masks. Then count all masks permitted by the size restriction. The distinction is useful because the first comparison retains the actual geometry of the family.

This is a finite version of the trace bound in Sauer \[A-Sauer\]. The stronger comparison with the full collection of shattered masks is the upper side of the sandwich theorem discussed in \[A-MR\]. We give a direct recursive proof. All dimensions and sizes are natural numbers. The result makes no statistical generalization claim by itself.

## A bridge from traces to masks

Let $`D` denote the family of double extensions of $`F` and $`P` its projection, as in Chapter 1. For the marked section of the shadow, the formula of Chapter 2 involves an intersection of two shadows. For a size argument it is enough to find a convenient smaller family inside that intersection.

*Lemma 3.1.* Every mask shattered by $`D` belongs to the marked section of the shadow of $`F`.

*Proof.* Both sections of $`F` contain $`D`, by the definition of a double extension. Apply the monotonicity of the shadow separately to each inclusion. A mask in the shadow of $`D` thus belongs to both shadows of sections, which is exactly where the marked section of the recursive formula accepts it.

*Lean.* bothLeft, bothRight, shadowBoth.
-/

theorem bothLeft (f : Family (n+1)) :
    included (both f) (side f false) := by
  intro w hw
  simp only [both, cap, Bool.and_eq_true] at hw
  exact hw.1

theorem bothRight (f : Family (n+1)) :
    included (both f) (side f true) := by
  intro w hw
  simp only [both, cap, Bool.and_eq_true] at hw
  exact hw.2

theorem shadowBoth (f : Family (n+1)) :
    included (shadow (both f)) (side (shadow f) true) := by
  intro w hw
  rw [keepShadow]
  simp only [cap, Bool.and_eq_true]
  exact ⟨shadowInc (bothLeft f) w hw,
    shadowInc (bothRight f) w hw⟩

/-!
*Theorem 3.2.* For every family $`F` on $`n` positions,

$$`|F|\le |S(F)|.`

*Proof.* In dimension zero the tests coincide. In positive dimension split the original count into the count of $`P` and the count of $`D`. Induction bounds each by its own shadow count. The first of those shadow counts is exactly the count in the unmarked section of $`S(F)`. Lemma 3.1 bounds the second by the count in the marked section of $`S(F)`. Adding gives the full shadow count on the right. This argument never needs to select one special labeling for each mask.

*Lean.* countShadow.
-/

theorem countShadow (f : Family n) :
    count f ≤ count (shadow f) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := ih (project f)
    have k := Nat.le_trans (ih (both f))
      (countInc (shadowBoth f))
    rw [← splitCount f, count, skipShadow]
    exact Nat.add_le_add h k

/-!
## A Pascal table with a strict cutoff

Let $`w(m)` be the number of positive bits in a mask. Define $`B(n,d)` to be the family of words of weight strictly less than $`d`. This is a Hamming ball about the blank word, using a strict boundary. The natural number $`d` is the first forbidden weight. A dimension bound of at most $`k` in the usual Vapnik-Chervonenkis convention corresponds to $`d=k+1`. With a strict cutoff we can also discuss the budget zero without assigning a negative natural dimension to any family.

Define $`P(n,d)` by the following recursion,

$$`\begin{aligned} P(0,d)&=\mathbf 1_{\{d>0\}},\\ P(n+1,0)&=0,\\ P(n+1,d+1)&=P(n,d+1)+P(n,d). \end{aligned}`

This form of the table uses only addition. In particular, budgets larger than the length are legitimate inputs. The recursion is the version of the binomial sum we will use in the main theorem.
-/

def weight : {n : Nat} → Word n → Nat
  | 0, .stop => 0
  | _+1, .put false w => weight w
  | _+1, .put true w => weight w + 1

def ball (n d : Nat) : Family n :=
  fun w => decide (weight w < d)

def pascal : Nat → Nat → Nat
  | 0, d => if 0 < d then 1 else 0
  | _+1, 0 => 0
  | k+1, d+1 => pascal k (d+1) + pascal k d

/-!
*Lemma 3.3.* The number of words in $`B(n,d)` is $`P(n,d)`.

*Proof.* Induct on length. At length zero the sole word has weight zero. At positive length and zero budget, a witness to a positive count would have negative weight, which is impossible. For budget $`d+1` an initial zero leaves the remaining allowance unchanged. An initial one permits a suffix exactly when its weight is below $`d`. The section counts therefore add according to the stated recursion.

*Lean.* ballLeft, ballRight, ballEmpty, ballSize.
-/

theorem ballLeft (n d : Nat) :
    side (ball (n+1) d) false = ball n d := by
  funext w
  simp [ball, side, weight]

theorem ballRight (n d : Nat) :
    side (ball (n+1) (d+1)) true = ball n d := by
  funext w
  simp [ball, side, weight]

theorem ballEmpty (n : Nat) :
    count (ball n 0) = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨w, hw⟩ := (countPositive _).mp hp
  simp [ball] at hw

theorem ballSize (n d : Nat) :
    count (ball n d) = pascal n d := by
  induction n generalizing d with
  | zero => cases d <;> rfl
  | succ n ih =>
    cases d with
    | zero => rw [ballEmpty, pascal]
    | succ d =>
      rw [count, ballLeft, ballRight, ih, ih, pascal]

/-!
## The trace theorem

Define the condition of having dimension below $`d` to mean that every shattered mask has weight strictly less than $`d`. This definition uses the full quantifier statement of Chapter 2. The theorem will accept a proof of that condition without requiring the user of the theorem to run the recursive shadow program.
-/

def below (f : Family n) (d : Nat) : Prop :=
  ∀ m, shatters f m → weight m < d

/-!
*Theorem 3.4.* The Sauer-Shelah bound states that if the dimension of $`F` is below $`d`, then

$$`|F|\le P(n,d).`

*Proof.* A positive answer from the shadow is a shattering certificate by Theorem 2.2. The dimension hypothesis therefore places that mask in $`B(n,d)`. Apply Lemma 1.1 to this inclusion, use Theorem 3.2 on the left, and identify the count on the right by Lemma 3.3.

*Lean.* shadowBudget, sauerShelah.
-/

theorem shadowBudget (f : Family n) (d : Nat)
    (h : below f d) :
    included (shadow f) (ball n d) := by
  intro m hm
  exact decide_eq_true (h m ((shadowCorrect f m).mp hm))

theorem sauerShelah (f : Family n) (d : Nat)
    (h : below f d) : count f ≤ pascal n d := by
  rw [← ballSize]
  exact Nat.le_trans (countShadow f)
    (countInc (shadowBudget f d h))

/-!
The count is for distinct words on one fixed list of cases. An application to a learning problem would need to connect its hypothesis class to such families for each relevant sample. A further argument would be needed to turn a statement about possible labelings into a bound for prediction error under a sampling law.

## Exercises

*Exercise 3.1.* Derive a linear bound on the number of labelings for families of dimension at most one. Prove the formula for every length, including zero.

*Hint.* Work out the strict cutoffs zero and one before using cutoff two.

*Solution 3.1.* At budget zero every row of the table is zero. At budget one the initial value is one and each update adds the preceding zero, leaving one. At budget two the initial value is again one and every update adds one. Hence $`P(n,2)=n+1`. Apply the trace theorem with first forbidden weight two.

*Lean.* pascalZero, pascalOne, pascalTwo, linearTrace.
-/

theorem pascalZero (n : Nat) : pascal n 0 = 0 := by
  cases n <;> rfl

theorem pascalOne (n : Nat) : pascal n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascal, pascalZero, ih]

theorem pascalTwo (n : Nat) : pascal n 2 = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascal, pascalOne, ih]

theorem linearTrace (f : Family n) (h : below f 2) :
    count f ≤ n+1 := by
  rw [← pascalTwo]
  exact sauerShelah f 2 h

/-!
*Exercise 3.2.* Determine the table entry when the first forbidden weight exceeds the length. Use the result to check the universal bound of Chapter 1.

*Hint.* Compare the Boolean test for the ball with the constant positive test.

*Solution 3.2.* By induction the weight of a word never exceeds the length, because a new bit adds at most one to the weight. Every word therefore passes the test under the stated strict inequality. The ball equals the full family, whose size is $`2^n`. In this range the table gives precisely the bound that requires no restriction on shattering.

*Lean.* weightBound, pascalFull.
-/

theorem weightBound (w : Word n) : weight w ≤ n := by
  induction w with
  | stop => exact Nat.le_refl 0
  | put b w ih =>
    cases b <;> simp only [weight] <;> omega

theorem pascalFull (n d : Nat) (h : n < d) :
    pascal n d = 2^n := by
  have he : ball n d = full n := by
    funext w
    exact decide_eq_true (Nat.lt_of_le_of_lt
      (weightBound w) h)
  rw [← ballSize, he, countFull]


/-!
# 4. Compression and the extremal examples

Chapter 3 gave a bound on trace size. To understand its sharpness we need families that realize the numerical bound while obeying the same shattering restriction. We will also ask whether a family can be reorganized, preserving its size, so that its members themselves give a collection of shattered masks for the original problem.

The operation studied here is a coordinate shift on a set system, in the tradition discussed in \[A-Shift\]. The word compression has another use in learning theory, where one tries to encode a labeled sample by keeping just a few of its examples. We are reorganizing a family of words. We do not claim an encoding or a reconstruction procedure for individual training samples.

## Sending the unmatched words down

Inspect the two possible extensions of each suffix. If only one extension is present, place it in the zero section. If both are present, keep one in each section. Formally the new zero section is the projection and the new one section is the family of double extensions. Continue the operation recursively on the shorter sections. In dimension zero leave the family unchanged.

Call this transformation $`C`. Its program resembles the shadow recursion. In the marked section it takes the intersection before making the recursive call. This order will let us use a count equality at every step.
-/

def compress : {n : Nat} → Family n → Family n
  | 0, f => f
  | _+1, f => fun
    | .put false m => compress (project f) m
    | .put true m => compress (both f) m

theorem lowComp (f : Family (n+1)) :
    side (compress f) false = compress (project f) :=
  rfl

theorem highComp (f : Family (n+1)) :
    side (compress f) true = compress (both f) :=
  rfl

/-!
*Theorem 4.1.* Compression preserves size and $`C(F)` is included in $`S(F)`.

*Proof.* Both conclusions are identities at length zero. For the count in positive dimension use the induction hypothesis on each new section. Their sizes reduce to the old projection and double-extension sizes, whose sum is the original count by Theorem 1.3. For inclusion, an unmarked word in the output has suffix in the compressed projection. By induction that suffix belongs to the shadow of the projection. A marked word has suffix in the compressed double extensions. By induction and Lemma 3.1 it belongs to the marked shadow section. These are exactly the two required tests.

*Lean.* lowComp, highComp, sizeCompress, compInShadow.
-/

theorem sizeCompress (f : Family n) :
    count (compress f) = count f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, lowComp, highComp, ih, ih, splitCount]

theorem compInShadow (f : Family n) :
    included (compress f) (shadow f) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro w hw
    cases w with
    | put b m =>
      cases b
      · exact ih (project f) m hw
      · exact shadowBoth f m (ih (both f) m hw)

/-!
*Lemma 4.2.* Compression preserves inclusion. Consequently the one section of a compressed family is contained in its zero section.

*Proof.* Use induction on word length. At zero return the assumed inclusion. If a suffix is in the smaller projection, it has an extension in some section. The corresponding larger section contains that extension as well. If both extensions are present, both are preserved. Apply induction to these two inclusions to obtain the required inclusions after recursion. Finally, apply monotonicity to the inclusion of the double extensions in the projection for one family.

*Lean.* compInc, nestedComp.
-/

theorem compInc {f g : Family n} (h : included f g) :
    included (compress f) (compress g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have a := sideInc h false
    have b := sideInc h true
    have low : included (project f) (project g) := by
      intro m hm
      simp only [project, cup, Bool.or_eq_true] at *
      exact hm.imp (a m) (b m)
    have high : included (both f) (both g) := by
      intro m hm
      simp only [both, cap, Bool.and_eq_true] at *
      exact ⟨a m hm.1, b m hm.2⟩
    intro w hw
    cases w with
    | put c m =>
      cases c
      · exact ih low m hw
      · exact ih high m hw

theorem nestedComp (f : Family (n+1)) :
    included (side (compress f) true)
      (side (compress f) false) :=
  compInc (bothInside f)

/-!
## When members and masks coincide

We now compare a family and its shadow as Boolean functions, a stronger requirement than equality of their counts. An equality test on all words is deliberate. It tells us exactly which masks the reorganized family shatters.

*Lemma 4.3.* Suppose $`F_1` is included in $`F_0` and each section equals its own shadow. Then $`F` equals its shadow.

*Proof.* The inclusion makes the projection equal to the zero section. Thus the unmarked shadow section equals the shadow of the zero section and hence that section itself. The marked shadow section is the intersection of the section shadows. Replace them by the sections themselves. Their intersection is the smaller section $`F_1`. Equality at each first bit gives equality of the functions.

*Lean.* absorbCup, absorbCap, fixedShadow.
-/

theorem absorbCup {f g : Family n} (h : included g f) :
    cup f g = f := by
  funext w
  have hw := h w
  unfold cup
  cases a : f w <;> cases b : g w <;> grind

theorem absorbCap {f g : Family n} (h : included g f) :
    cap f g = g := by
  funext w
  have hw := h w
  unfold cap
  cases a : f w <;> cases b : g w <;> grind

theorem fixedShadow (f : Family (n+1))
    (h : included (side f true) (side f false))
    (a : shadow (side f false) = side f false)
    (b : shadow (side f true) = side f true) :
    shadow f = f := by
  have low : side (shadow f) false = side f false := by
    rw [skipShadow, project, absorbCup h, a]
  have high : side (shadow f) true = side f true := by
    rw [keepShadow, a, b, absorbCap h]
  funext w
  cases w with
  | put c w =>
    cases c
    · exact congrFun low w
    · exact congrFun high w

/-!
*Theorem 4.4.* The shadow of $`C(F)` is $`C(F)` itself. Every mask shattered after compression was already shattered before compression.

*Proof.* At length zero compression and the shadow are identity operations. At positive length the two compressed sections satisfy the inclusion from Lemma 4.2. Each section is the compression of a shorter family, so induction makes it equal to its own shadow. Use Lemma 4.3. For the last assertion translate shattering back to membership by Theorem 2.2, use the equality just obtained and apply the inclusion of Theorem 4.1.

*Lean.* compressedFixed, noNewMasks.
-/

theorem compressedFixed (f : Family n) :
    shadow (compress f) = compress f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply fixedShadow _ (nestedComp f)
    · exact ih (project f)
    · exact ih (both f)

theorem noNewMasks (f : Family n) (m : Word n)
    (h : shatters (compress f) m) : shatters f m := by
  rw [← shadowCorrect, compressedFixed] at h
  exact (shadowCorrect f m).mp (compInShadow f m h)

/-!
*Figure 4. One step in a compression.*

Dark circles show membership for a fixed suffix. Compare the original pair of bits with the union and intersection used before the recursive calls.

## Exercises

*Exercise 4.1.* Show that the Hamming ball $`B(n,d)` is equal to its own shadow at every natural budget, even if the budget is zero.

*Hint.* Describe its one section using natural subtraction, which stops at zero.

*Solution 4.1.* Membership after prefixing a one means that the suffix weight plus one is below $`d`. Equivalently the suffix weight is below the truncated difference $`d-1`. Membership after prefixing a zero allows the full original budget. Hence the one section lies in the zero section. The length-zero statement is immediate. Induction at the two respective budgets now permits the use of Lemma 4.3.

*Lean.* rightBudget, ballFixed.
-/

theorem rightBudget (n d : Nat) :
    side (ball (n+1) d) true = ball n (d-1) := by
  cases d with
  | zero =>
    funext w
    simp [ball, side, weight]
  | succ d => exact ballRight n d

theorem ballFixed (n d : Nat) :
    shadow (ball n d) = ball n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    apply fixedShadow
    · rw [rightBudget, ballLeft]
      intro w hw
      simp only [ball, decide_eq_true_eq] at hw ⊢
      omega
    · rw [ballLeft, ih]
    · rw [rightBudget, ih]

/-!
*Exercise 4.2.* Show that the bound of Theorem 3.4 is attained at every length and every cutoff. Give a single comparison between a general admissible family and a specific maximizer.

*Hint.* Use the preceding exercise to check the dimension restriction directly on the proposed maximizer.

*Solution 4.2.* A shattered mask of the ball belongs to its shadow by Theorem 2.2, hence to the ball by Exercise 4.1. Its weight is below the cutoff, so the ball is admissible. Its count is the table value by Lemma 3.3. An arbitrary family obeying the same restriction cannot have larger count by Theorem 3.4. This proves attainment without requiring uniqueness of a maximizer.

*Lean.* ballBelow, sharpTrace.
-/

theorem ballBelow (n d : Nat) : below (ball n d) d := by
  intro m hm
  rw [← shadowCorrect, ballFixed] at hm
  exact of_decide_eq_true hm

theorem sharpTrace (n d : Nat) :
    below (ball n d) d ∧
    count (ball n d) = pascal n d ∧
    ∀ f : Family n, below f d →
      count f ≤ count (ball n d) := by
  refine ⟨ballBelow n d, ballSize n d, ?_⟩
  intro f h
  rw [ballSize]
  exact sauerShelah f d h

/-!
# 5. The version space after a stream of examples

We now give the learner a finite list of prediction rules. Each rule is a function on a type of cases $`X`, with a Boolean output. A case could be a graph, a feature vector, or a proposed mathematical assertion encoded by a data structure. Nothing in the following update inspects the representation of a case. It asks each surviving rule for its answer and compares that answer with the label received.

There are two worthwhile counts. One is the number of distinct prediction words on a fixed query list. The other is the number of surviving entries in the original list of rules. We keep multiplicity in the latter quantity. If a designer enters the same rule several times, we treat those copies as separate votes. This convention avoids any test for equality of functions on the entire case space. The question of whether the two counts can be compared will guide the first part of the chapter.

The historical setting for the next chapters is the mistake-bound model of Littlestone \[A-Lit\]. The learner receives cases in sequence, predicts a bit, and then sees the correct bit. We study a realizable protocol in which at least one original rule agrees with the complete record. A prediction method will be judged on all such records. No assumption of independent sampling is imposed.

## From rules to a trace

Write $`H` for a list of rules. Given $`x` and $`b`, denote by $`H[x=b]` the list filtered to retain rules answering $`b` on $`x`. A rule produces a word on a query list by evaluating the cases in order. Define the trace $`T(H,L)` on a query list $`L` to accept a word if some rule in $`H` produces it. The result is a family in the sense of Chapter 1. In particular, queries may be repeated and the input type need not be finite.
-/

abbrev Rule (X : Type) := X → Bool
abbrev Pool (X : Type) := List (Rule X)
abbrev Data (X : Type) := List (X × Bool)

variable {X : Type}

def retain (hs : Pool X) (x : X) (b : Bool) : Pool X :=
  hs.filter (fun h => h x == b)

def answers (h : Rule X) :
    (xs : List X) → Word xs.length
  | [] => .stop
  | x :: xs => .put (h x) (answers h xs)

def traceSet (hs : Pool X) (xs : List X) :
    Family xs.length :=
  fun w => hs.any (fun h => decide (answers h xs = w))

/-!
*Lemma 5.1.* A rule survives a single update exactly when it was present and gives the specified answer. A word belongs to the trace exactly when it is produced by a listed rule. The section of the trace at a first answer $`b` is the trace on the remaining queries of the updated list.

*Proof.* The first two assertions unpack the Boolean filter and existential search. For the section identity, a rule producing a word beginning with $`b` must give that answer to the first case and produce the suffix on the remaining list. These two conditions follow from equality of the leading constructors. Conversely each rule surviving the filter and producing the suffix also produces the entire word after restoring the leading query. This proves equality of the two Boolean tests for every suffix.

*Lean.* retainMem, traceMem, traceSection.
-/

theorem retainMem (hs : Pool X) (x : X) (b : Bool)
    (h : Rule X) :
    h ∈ retain hs x b ↔ h ∈ hs ∧ h x = b := by
  simp [retain]

theorem traceMem (hs : Pool X) (xs : List X)
    (w : Word xs.length) :
    traceSet hs xs w = true ↔
      ∃ h ∈ hs, answers h xs = w := by
  simp [traceSet]

theorem traceSection (hs : Pool X) (x : X)
    (xs : List X) (b : Bool) :
    side (traceSet hs (x :: xs)) b =
      traceSet (retain hs x b) xs := by
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [side, traceMem, traceMem]
  simp only [answers, Word.put.injEq, retainMem]
  constructor
  · rintro ⟨h, hm, hb, hw⟩
    exact ⟨h, ⟨hm, hb⟩, hw⟩
  · rintro ⟨h, ⟨hm, hb⟩, hw⟩
    exact ⟨h, hm, hb, hw⟩

/-!
*Theorem 5.2.* The two possible updates at a case have lengths summing to the length of the current list. The size of the trace on any query list is at most the length of the list of rules.

*Proof.* For the first claim induct on the rule list. A new rule contributes to precisely one of the two filtered lists according to its Boolean answer. The empty list contributes zero on both sides.

For the second claim induct on the query list, keeping the rule list arbitrary. With no queries the only possible word is empty. An empty rule list gives count zero, while a nonempty one has length at least one. At a new leading query use Lemma 5.1 to count the two sections as shorter traces. Induction bounds each by the corresponding filtered length. The first claim now supplies the required sum.

*Lean.* retainSplit, traceBound.
-/

theorem retainSplit (hs : Pool X) (x : X) :
    (retain hs x false).length +
      (retain hs x true).length = hs.length := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    unfold retain at *
    simp at ih
    cases hv : h x <;> simp [hv] <;> omega

theorem traceBound (hs : Pool X) (xs : List X) :
    count (traceSet hs xs) ≤ hs.length := by
  induction xs generalizing hs with
  | nil =>
    cases hs with
    | nil => exact Nat.le_refl 0
    | cons h hs =>
      have hb := wordBound (traceSet (h :: hs) [])
      simp only [List.length_nil, Nat.pow_zero] at hb
      exact Nat.le_trans hb (by simp)
  | cons x xs ih =>
    change count (n := xs.length+1) _ ≤ _
    rw [count, traceSection, traceSection]
    have a := ih (retain hs x false)
    have b := ih (retain hs x true)
    have t := retainSplit hs x
    omega

/-!
## No forgotten labels

An example is a pair $`(x,b)` and a record is a finite list of examples. The version space $`V(H,D)` starts with the list $`H` and applies the filter in the order of the record $`D`. The record is called realizable if some rule remains. Our definitions store rules themselves, without compiling them into a list of observed words. This lets a surviving rule answer a case outside the record.
-/

def version (hs : Pool X) : Data X → Pool X
  | [] => hs
  | (x,b) :: ds => version (retain hs x b) ds

def possible (hs : Pool X) (ds : Data X) : Prop :=
  ∃ h, h ∈ version hs ds

/-!
*Theorem 5.3.* A rule is in the final version space exactly when it is an original rule and satisfies every example in the record. Processing a concatenation produces the same list as processing each part successively.

*Proof.* Use induction on the record for the membership statement. The empty record adds no condition. The induction hypothesis on the remaining record gives membership in the updated list and agreement on the tail. Expand membership by Lemma 5.1. The additional equation is precisely agreement on the first example. Conversely the condition on every example supplies both that equation and all the tail equations.

For concatenation induct on the first record. An empty first part makes no change. For a first example both computations apply the same filter and the shorter concatenation identity applies with that updated initial list. This second argument proves equality of ordered lists, including all multiplicities.

*Lean.* versionMem, versionAppend.
-/

theorem versionMem (hs : Pool X) (ds : Data X)
    (h : Rule X) :
    h ∈ version hs ds ↔
      h ∈ hs ∧ ∀ z ∈ ds, h z.1 = z.2 := by
  induction ds generalizing hs with
  | nil => simp [version]
  | cons z ds ih =>
    obtain ⟨x, b⟩ := z
    simp [version, ih, retainMem, and_assoc]

theorem versionAppend (hs : Pool X) (ds es : Data X) :
    version hs (ds ++ es) = version (version hs ds) es := by
  induction ds generalizing hs with
  | nil => rfl
  | cons z ds ih =>
    obtain ⟨x, b⟩ := z
    rw [List.cons_append, version, version, ih]

/-!
## Exercises

*Exercise 5.1.* Prove that repeating the same labeled case twice in succession leaves exactly the list obtained from one presentation. Prove also that a record containing both labels at one case is impossible, even if the conflicting examples are far apart.

*Hint.* For the first claim reason about one retained rule at a time. For the second claim consider the constraints on a proposed final survivor.

*Solution 5.1.* In two consecutive filters with the same test, a rejected rule disappears in the first pass. An accepted rule passes again. Induction on the list therefore gives the same retained list. For inconsistent labels, Theorem 5.3 would force a surviving function to be both false and true at the same argument. The two Boolean constructors are distinct, so no such rule survives.

*Lean.* retainTwice, conflict.
-/

theorem retainTwice (hs : Pool X) (x : X) (b : Bool) :
    retain (retain hs x b) x b = retain hs x b := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    unfold retain at *
    by_cases hv : h x = b <;> simp [hv, ih]

theorem conflict (hs : Pool X) (ds : Data X)
    (x : X) (a : (x,false) ∈ ds) (b : (x,true) ∈ ds) :
    ¬ possible hs ds := by
  rintro ⟨h, hh⟩
  have ok := ((versionMem hs ds h).mp hh).2
  have ha : h x = false := ok _ a
  have hb : h x = true := ok _ b
  simp [ha] at hb

/-!
*Exercise 5.2.* Compare any two records that contain the same labeled examples, allowing arbitrary order and repeated occurrences. Derive equality of their final traces on every new query list.

*Hint.* Membership in the final list is enough. The trace definition only asks for one witness.

*Solution 5.2.* For any fixed rule the two universal agreement conditions of Theorem 5.3 are equivalent by the assumed membership equivalence of the records. Thus the same rules survive. For each proposed prediction word on the new questions, transport its existential witness between the two version spaces. This proves equality of the Boolean membership functions without requiring any decision procedure for equality of rules.

*Lean.* sameSurvivors, sameFuture.
-/

theorem sameSurvivors (hs : Pool X) (ds es : Data X)
    (h : ∀ z, z ∈ ds ↔ z ∈ es) (f : Rule X) :
    f ∈ version hs ds ↔ f ∈ version hs es := by
  simp only [versionMem, h]

theorem sameFuture (hs : Pool X) (ds es : Data X)
    (h : ∀ z, z ∈ ds ↔ z ∈ es) (xs : List X) :
    traceSet (version hs ds) xs =
      traceSet (version hs es) xs := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [traceMem, sameSurvivors hs ds es h]

/-!
# 6. Paying for mistakes with surviving votes

A predictor knows a finite list of rules and must answer each case before learning its label. Training error on the final record is of little use for scoring these answers. A procedure could change its answer every time it sees its own error. The quantity we charge is the number of wrong answers at the times they were given.

The halving algorithm in \[A-Lit, Theorem 1\] keeps all still consistent rules and predicts the majority answer. Here we give a bound in integer arithmetic. It keeps track of the number of votes remaining at the end, rather than replacing that number immediately by the minimum possible in a realizable record. This distinction also lets us state a precise result when a prefix of the data becomes inconsistent.

## The protocol as a state machine

An arbitrary deterministic predictor has a state in a type $`S`, a function giving its answer from the state and current case, and a transition function of the state, case and revealed label. No transition has access to later labels in the supplied record. A prediction can use every bit of previous information if the state is large enough. We put no finite bound on the number of states.

Write $`e(a,b)` for zero if $`a=b` and one otherwise. The mistake count on the empty record is zero. At a first observation $`(x,b)` we charge $`e(a,b)` with $`a` the current prediction, apply the transition and recurse on the remaining observations. We also define the state reached after processing the record, without keeping its count.
-/

variable {S : Type}

abbrev Guess (S X : Type) := S → X → Bool
abbrev Update (S X : Type) := S → X → Bool → S

def charge (a b : Bool) : Nat := if a = b then 0 else 1

def moves (u : Update S X) (s : S) : Data X → S
  | [] => s
  | (x,b) :: ds => moves u (u s x b) ds

def errors (g : Guess S X) (u : Update S X)
    (s : S) : Data X → Nat
  | [] => 0
  | (x,b) :: ds =>
    charge (g s x) b + errors g u (u s x b) ds

/-!
*Lemma 6.1.* The error count on a concatenated record is the count on the first part plus the count on the second starting in the state reached after the first. With the update of Chapter 5 the reached state is the version space.

*Proof.* Induct on the first part with arbitrary initial state. For the empty part the two terms are zero and the original count. For a nonempty part take the first charge on both sides. Apply induction to the remaining part with the new state and regroup the charges. For the version space assertion, both recursions start from the supplied list at an empty record and process a leading example by applying the same filter. Induction identifies their outputs.

*Lean.* errorsAppend, movesRetain.
-/

theorem errorsAppend (g : Guess S X) (u : Update S X)
    (s : S) (ds es : Data X) :
    errors g u s (ds ++ es) =
      errors g u s ds + errors g u (moves u s ds) es := by
  induction ds generalizing s with
  | nil => simp [errors, moves]
  | cons z ds ih =>
    obtain ⟨x,b⟩ := z
    rw [List.cons_append, errors, errors, moves, ih]
    omega

theorem movesRetain (hs : Pool X) (ds : Data X) :
    moves retain hs ds = version hs ds := by
  induction ds generalizing hs with
  | nil => rfl
  | cons z ds ih =>
    obtain ⟨x,b⟩ := z
    rw [moves, version, ih]

/-!
## A one-step certificate

A local condition will let us analyze any voting strategy that uses the version space for its state. At a case $`x` and possible answer $`b`, let $`H'=H[x=b]`. We ask that

$$`2^{e(g(H,x),b)}|H'|\le |H|.`

This is an obligation on the prediction rule for both possible labels. It makes no promise about whether either answer is actually realizable. The list may already be empty. We resolve ties in the majority rule by predicting zero.
-/

def majority (hs : Pool X) (x : X) : Bool :=
  decide ((retain hs x false).length <
          (retain hs x true).length)

def pays (g : Guess (Pool X) X) : Prop :=
  ∀ hs x b, 2 ^ charge (g hs x) b *
    (retain hs x b).length ≤ hs.length

/-!
*Proposition 6.2.* The majority rule satisfies the local condition.

*Proof.* For either answer the surviving length is at most the original length, by the partition identity of Theorem 5.2. On a wrong answer the surviving side had no more votes than the predicted one. If the true label was one, a tied vote also satisfies this condition. In either wrong case doubling the surviving size is bounded by the sum of the two sides. This is the original size.

*Lean.* retainedLength, majorityPays.
-/

theorem retainedLength (hs : Pool X) (x : X)
    (b : Bool) : (retain hs x b).length ≤ hs.length := by
  have h := retainSplit hs x
  cases b <;> omega

theorem majorityPays : pays (majority (X := X)) := by
  intro hs x b
  have h := retainSplit hs x
  by_cases e : (retain hs x false).length <
      (retain hs x true).length
  · cases b <;> simp [majority, e, charge] <;> omega
  · cases b <;> simp [majority, e, charge] <;> omega

/-!
*Theorem 6.3.* For any rule satisfying the local condition let $`m` be its error count with the version space update on a record $`D`. Then

$$`2^m |V(H,D)|\le |H|.`

*Proof.* On the empty record the multiplier is one. For a first case apply induction to the suffix and the survivor list $`H'`. Multiply that inequality by the power of two corresponding to the first charge. Its right side is bounded by $`|H|` by the local condition. Its left side has the product of two powers, which combine by addition of the charges. The terminal list is the same in the suffix calculation and in the complete run, by the definition of the update. This proves the claim even when the terminal list is empty.

*Lean.* chargeProduct.
-/

theorem chargeProduct (g : Guess (Pool X) X)
    (hg : pays g) (hs : Pool X) (ds : Data X) :
    2 ^ errors g retain hs ds *
      (version hs ds).length ≤ hs.length := by
  induction ds generalizing hs with
  | nil => simp [errors, version]
  | cons z ds ih =>
    obtain ⟨x,b⟩ := z
    rw [errors, version, Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (ih (retain hs x b)))
      (hg hs x b)

/-!
*Corollary 6.4.* On a realizable record the majority rule satisfies $`2^m\le |H|`. In particular if $`|H|<2^k`, the number of mistakes is strictly less than $`k`.

*Proof.* A surviving rule implies a nonzero terminal length. The integer one is therefore a lower bound for that length. Multiply by $`2^m` and apply Theorem 6.3 with Proposition 6.2. If $`k\le m`, monotonicity of the powers of two gives $`2^k\le2^m`, contradicting the strict size assumption.

*Lean.* survivorLength, halving, strictMistakes.
-/

theorem survivorLength (hs : Pool X) (ds : Data X)
    (h : possible hs ds) : 1 ≤ (version hs ds).length := by
  obtain ⟨f, hf⟩ := h
  cases he : version hs ds with
  | nil => simp [he] at hf
  | cons a as => simp

theorem halving (hs : Pool X) (ds : Data X)
    (h : possible hs ds) :
    2 ^ errors majority retain hs ds ≤ hs.length := by
  have e := chargeProduct majority majorityPays hs ds
  have g := Nat.mul_le_mul_left
    (2 ^ errors majority retain hs ds)
    (survivorLength hs ds h)
  rw [Nat.mul_one] at g
  exact Nat.le_trans g e

theorem strictMistakes (hs : Pool X) (ds : Data X)
    (h : possible hs ds) (k : Nat)
    (small : hs.length < 2^k) :
    errors majority retain hs ds < k := by
  apply Nat.lt_of_not_ge
  intro hk
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  exact Nat.not_le_of_lt small
    (Nat.le_trans a (halving hs ds h))

/-!
The result measures a number of mistakes over an entire record. It does not concern the number of examples required to identify a rule uniquely. Nor does the argument construct a computationally efficient representation of a large version space. The distinction between the statistical cost and the cost of computing a prediction is especially important for a rule defined by counting survivors.

*Figure 6. A possible history of mistakes.*

Each arrow marks a mistaken prediction at a tied vote. The highlighted half survives to the next round. Theorem 6.3 allows intervening correct predictions and unequal splits.

## Exercises

*Exercise 6.1.* In a list with exactly one rule, prove that a realizable record has zero majority mistakes. Then construct a two-rule list and a realizable record achieving one mistake.

*Hint.* Apply the strict bound with exponent one. For the second part choose constant rules and exploit the convention at a tie.

*Solution 6.1.* A singleton has length one, strictly below $`2^1`. A natural mistake count below one is zero. On the one-point case space take the two constant rules with opposite answers. At the only trial reveal the positive label. The initial tie produces a negative prediction. The positive rule survives and the total charge is exactly one. Thus the factor of two in the local certificate can be attained.

*Lean.* singletonClean, tiedMistake.
-/

theorem singletonClean (f : Rule X) (ds : Data X)
    (h : possible [f] ds) :
    errors majority retain [f] ds = 0 := by
  have a := strictMistakes [f] ds h 1 (by simp)
  omega

def tied : Pool Unit := [fun _ => false, fun _ => true]

theorem tiedMistake :
    possible tied [((),true)] ∧
    errors majority retain tied [((),true)] = 1 ∧
    2 * (retain tied () true).length = tied.length := by
  refine ⟨⟨fun _ => true, ?_⟩, rfl, rfl⟩
  exact List.mem_cons_self

/-!
*Exercise 6.2.* Prove that a realizable record with at least $`k` terminal votes has enough initial votes to pay $`k` copies of the mistake multiplier. Deduce that if a majority run keeps strictly more than half of its initial votes, it makes no mistakes.

*Hint.* The product inequality is stronger than its realizable specialization.

*Solution 6.2.* Replace the terminal length by the lower bound $`k` using monotonicity of multiplication. This step even works without realizability. If there had been a mistake, the multiplier would be at least two. Multiplying this inequality by the terminal length contradicts the assumption that twice that length exceeds the initial one.

*Lean.* multipleSurvivors, majorityClean.
-/

theorem multipleSurvivors (hs : Pool X) (ds : Data X)
    (k : Nat) (h : k ≤ (version hs ds).length) :
    2 ^ errors majority retain hs ds * k ≤ hs.length :=
  Nat.le_trans (Nat.mul_le_mul_left _ h)
    (chargeProduct majority majorityPays hs ds)

theorem majorityClean (hs : Pool X) (ds : Data X)
    (h : hs.length < 2 * (version hs ds).length) :
    errors majority retain hs ds = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hm
  have a : 2 ≤ 2 ^ errors majority retain hs ds :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ errors majority retain hs ds from hm)
  have b := Nat.mul_le_mul_right
    (version hs ds).length a
  exact Nat.not_le_of_lt h (Nat.le_trans b
    (chargeProduct majority majorityPays hs ds))


/-!
# 7. Questions chosen after the answers

An examiner has a list of candidate rules. Instead of committing to the entire examination in advance, she asks one question and uses the answer to choose the next. For a difficult examination she wants a reserve of possibilities after either answer. A reserve consisting of many nearly identical votes might be less useful than a much smaller reserve admitting a carefully balanced sequence of new questions.

Littlestone \[A-Lit\] introduces complete mistake trees to describe this adversarial situation. We encode the existence of a tree recursively. The questions belong to $`X`, the two possible edge labels are Boolean answers, and the rules at a child are exactly the survivors after the label on the corresponding edge. A witness for a root question and witnesses for both smaller trees contain all the information needed in our proofs. We do not have to store a drawing of the tree.

## Depth as a predicate

Write $`T_d(H)` for the assertion that a complete tree of depth $`d` exists from the pool $`H`. At depth zero require at least one surviving rule. For depth $`d+1` require a case $`x` such that

$$`T_d(H[x=0])\quad\text{and}\quad T_d(H[x=1]).`

The two subtrees may use different subsequent cases. The leading existential choice is made before seeing the bit, and the subtree choices are inside the corresponding branches. This order of choices is the key difference from prescribing one common list of cases. Our predicate treats the absence of even a depth-zero tree separately from the presence of a nonempty pool with no useful split.
-/

def splits : Nat → Pool X → Prop
  | 0, hs => ∃ h, h ∈ hs
  | d+1, hs => ∃ x,
    splits d (retain hs x false) ∧
    splits d (retain hs x true)

def narrower (hs ks : Pool X) : Prop :=
  ∀ f, f ∈ hs → f ∈ ks

/-!
*Lemma 7.1.* Adding available rules preserves the existence of a tree of any given depth. A tree available after a restriction is therefore available before it, and depth $`d+1` implies depth $`d` in the original pool.

*Proof.* If the smaller pool has a witness at a leaf, that rule is also in the larger pool. For an internal node, use the same question in the larger pool. Each answer retains every rule that survived on the smaller side, by Lemma 5.1. Induct on depth in both children. A single restriction keeps only members of the original pool. Apply monotonicity to that inclusion. In particular, the zero child of a tree of depth $`d+1` already supplies a tree of depth $`d` that can be used before restricting.

*Lean.* narrowRetain, treeMono, treeBefore, treeShorter.
-/

theorem narrowRetain {hs ks : Pool X}
    (h : narrower hs ks) (x : X) (b : Bool) :
    narrower (retain hs x b) (retain ks x b) := by
  intro f hf
  rw [retainMem] at hf ⊢
  exact ⟨h f hf.1, hf.2⟩

theorem treeMono {hs ks : Pool X} (d : Nat)
    (h : narrower hs ks) (t : splits d hs) :
    splits d ks := by
  induction d generalizing hs ks with
  | zero =>
    obtain ⟨f, hf⟩ := t
    exact ⟨f, h f hf⟩
  | succ d ih =>
    obtain ⟨x, a, b⟩ := t
    exact ⟨x, ih (narrowRetain h x false) a,
      ih (narrowRetain h x true) b⟩

theorem treeBefore (hs : Pool X) (x : X) (b : Bool)
    (d : Nat) (t : splits d (retain hs x b)) :
    splits d hs := by
  apply treeMono d _ t
  intro f hf
  exact ((retainMem hs x b f).mp hf).1

theorem treeShorter (hs : Pool X) (d : Nat)
    (t : splits (d+1) hs) : splits d hs := by
  obtain ⟨x, a, _⟩ := t
  exact treeBefore hs x false d a

/-!
*Proposition 7.2.* A complete tree of depth $`d` requires at least $`2^d` initial entries.

*Proof.* A leaf has at least one rule. At an internal node both filtered lists must contain at least $`2^d` rules if the two child trees have depth $`d`, by induction. Their lengths sum to the original length by Theorem 5.2. This gives at least twice the lower bound for a child. No assumption of distinct entries was used.

*Lean.* treeSize.
-/

theorem treeSize (hs : Pool X) (d : Nat)
    (t : splits d hs) : 2^d ≤ hs.length := by
  induction d generalizing hs with
  | zero =>
    obtain ⟨f, hf⟩ := t
    cases hs with
    | nil => simp at hf
    | cons h hs => simp
  | succ d ih =>
    obtain ⟨x,a,b⟩ := t
    have ha := ih _ a
    have hb := ih _ b
    have e := retainSplit hs x
    rw [Nat.pow_succ]
    omega

/-!
## What the tree can force

The tree does not need to know how the predictor stores its past. In the next statement the state, transition and prediction functions are completely arbitrary. The adversarial record may depend on all three. Requiring a single record that defeats every rule at once would be a different quantifier order.

*Theorem 7.3.* Suppose $`T_d(H)`. For every deterministic state machine and initial state there exists a realizable record of length exactly $`d` on which the machine makes exactly $`d` mistakes.

*Proof.* At depth zero use the empty record. The nonempty pool at the leaf certifies realizability. At positive depth present the root question and give the answer opposite the machine's prediction. Both answers lead to available trees, so in particular the chosen one does. Charge one mistake and apply induction in that child using the actual new predictor state. Prefix the question and opposite answer to the resulting record. Its length and mistake count have each increased by one. The final survivor supplied by induction also survives the complete record because the child's original list already imposed the root answer.

*Lean.* treeForces.
-/

theorem treeForces (g : Guess S X) (u : Update S X)
    (s : S) (hs : Pool X) (d : Nat)
    (t : splits d hs) :
    ∃ ds : Data X, possible hs ds ∧ ds.length = d ∧
      errors g u s ds = d := by
  induction d generalizing s hs with
  | zero => exact ⟨[], t, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨x, hl, hr⟩ := t
    let b := !(g s x)
    have sub : splits d (retain hs x b) := by
      cases b
      · exact hl
      · exact hr
    obtain ⟨ds,hp,hlen,he⟩ :=
      ih (u s x b) _ sub
    have fee : charge (g s x) b = 1 := by
      unfold b
      cases g s x <;> rfl
    refine ⟨(x,b) :: ds, hp, ?_, ?_⟩
    · simp [hlen]
    · rw [errors, fee, he, Nat.add_comm]

/-!
*Corollary 7.4.* If a predictor from a specified initial state makes at most $`k` mistakes on every realizable record, no complete tree of depth $`k+1` exists.

*Proof.* A tree at that depth supplies a realizable record with $`k+1` mistakes by Theorem 7.3. Applying the assumed upper bound to that record gives a contradiction. The initial state remains fixed throughout the argument.

*Lean.* noDeepTree.
-/

theorem noDeepTree (g : Guess S X) (u : Update S X)
    (s : S) (hs : Pool X) (k : Nat)
    (h : ∀ ds, possible hs ds → errors g u s ds ≤ k) :
    ¬ splits (k+1) hs := by
  intro t
  obtain ⟨ds,hp,_,he⟩ := treeForces g u s hs _ t
  have le := h ds hp
  omega

/-!
*Figure 7. Labels determine the next question.*

Left and right children stand for different future cases. To follow a branch, choose a label at the root and then use the case stored at that child.

## Exercises

*Exercise 7.1.* Suppose a fixed query list of length $`d` produces all possible prediction words in the initial pool. Show that it already certifies a tree of depth $`d`, even though it makes no adaptive choices.

*Hint.* Use the section identity for traces. Pay attention to the empty query list.

*Solution 7.1.* At an empty query list the hypothesis includes acceptance of the empty word. Its witnessing rule gives a depth-zero tree. At a leading query $`x`, prepend either answer to each possible suffix. Fullness gives acceptance, so Lemma 5.1 gives a full trace on the tail in each filtered pool. Induct on the query list and combine the two resulting trees under the question $`x`.

*Lean.* treeOfTrace.
-/

theorem treeOfTrace (hs : Pool X) (xs : List X)
    (h : ∀ w, traceSet hs xs w = true) :
    splits xs.length hs := by
  induction xs generalizing hs with
  | nil =>
    obtain ⟨f,hf,_⟩ := (traceMem hs [] .stop).mp
      (h .stop)
    exact ⟨f,hf⟩
  | cons x xs ih =>
    have sub (b : Bool) :
        splits xs.length (retain hs x b) := by
      apply ih
      intro w
      rw [← traceSection]
      exact h (.put b w)
    exact ⟨x, sub false, sub true⟩

/-!
*Exercise 7.2.* Give a two-case pool with exactly four rules and a complete depth-two tree. Prove that no depth-three tree exists. Conclude that the majority mistake bound is tight on this pool.

*Hint.* Use the Boolean case type and the two constant rules together with the identity and its negation.

*Solution 7.2.* Ask first at zero and then at one. The two constants yield the constant words. The identity and its negation give the other two words. The preceding exercise supplies a depth-two tree. A third level would require at least eight entries by Proposition 7.2, but only four are present. Apply Theorem 7.3 to the majority predictor for the lower bound. Corollary 6.4 with cutoff three gives at most two mistakes on every realizable record.

*Lean.* fourComplete, fourSharp.
-/

def four : Pool Bool :=
  [fun _ => false, fun _ => true, id, Bool.not]

theorem fourComplete : splits 2 four := by
  apply treeOfTrace four [false,true]
  intro w
  cases w with
  | put a w =>
    cases w with
    | put b w =>
      cases w
      cases a <;> cases b <;> decide

theorem fourSharp :
    (¬ splits 3 four) ∧
    (∃ ds, possible four ds ∧
      errors majority retain four ds = 2) ∧
    ∀ ds, possible four ds →
      errors majority retain four ds ≤ 2 := by
  constructor
  · intro t
    have h := treeSize four 3 t
    exact (by decide : ¬ (2^3 ≤ four.length)) h
  constructor
  · obtain ⟨ds,h,_,e⟩ :=
      treeForces majority retain four four 2 fourComplete
    exact ⟨ds,h,e⟩
  · intro ds h
    have b := strictMistakes four ds h 3 (by decide)
    omega

/-!
# 8. A prediction strategy from a forbidden tree

Suppose the examiner cannot build a complete tree of depth $`k+1`. Does that fact alone let us give answers with at most $`k` mistakes? Chapter 7 established one direction. We now construct a predictor for the converse when all possible cases can be enumerated. The rule uses a mistake budget, which we decrease only after an incorrect prediction. Instead of computing a numerical dimension, it tests directly whether one child admits a tree at the current budget.

This is a budget formulation of the optimal mistake principle in Theorem 3 of Littlestone \[A-Lit\]. The standard optimal algorithm compares the two subtree depths. Our procedure only asks a question about one depth in one subtree at a time. We will prove an optimal worst-case guarantee for a correctly chosen budget. There is no assertion that the two algorithms give identical predictions on every history.

## An executable depth test

Supply a list $`L` of cases and a proof that every case in $`X` occurs in $`L`. Repetition in this list is allowed. The program for a depth-zero test checks that the pool is nonempty. At a positive depth it searches the list for a possible root whose two children both pass the preceding test. Recursion always decreases the requested depth. In applications the availability of all cases as an explicit list is a serious restriction. We use it to obtain a concrete Boolean function with a proof of correctness, without an abstract decision oracle for the existence of trees.
-/

def listsAll (xs : List X) : Prop := ∀ x, x ∈ xs

def treeTest (xs : List X) : Nat → Pool X → Bool
  | 0, hs => !hs.isEmpty
  | k+1, hs => xs.any fun x =>
    treeTest xs k (retain hs x false) &&
    treeTest xs k (retain hs x true)

/-!
*Lemma 8.1.* If the case list contains every case, the depth test answers positively exactly when the requested tree exists.

*Proof.* Inspect the empty and nonempty pools at depth zero, taking the first rule as witness for a nonempty list. For a positive depth expand the search. A successful entry supplies a root question and two successful smaller tests, hence both trees by induction. Conversely any root in the definition of a tree belongs to the case list by hypothesis, and the two subtrees give positive tests at that entry by induction.

*Lean.* testSpec.
-/

theorem testSpec (xs : List X) (all : listsAll xs)
    (d : Nat) (hs : Pool X) :
    treeTest xs d hs = true ↔ splits d hs := by
  induction d generalizing hs with
  | zero =>
    cases hs with
    | nil => simp [treeTest, splits]
    | cons f hs =>
      constructor
      · intro _
        exact ⟨f, List.mem_cons_self⟩
      · intro _
        rfl
  | succ d ih =>
    simp only [treeTest, List.any_eq_true,
      Bool.and_eq_true, ih]
    constructor
    · rintro ⟨x,_,a,b⟩
      exact ⟨x,a,b⟩
    · rintro ⟨x,a,b⟩
      exact ⟨x,all x,a,b⟩

/-!
## The budget invariant

A state consists of the current pool $`H` and the remaining natural budget $`k`. On seeing a case $`x` we predict one precisely when the one child admits depth $`k` according to the test. After the answer $`b`, replace the pool by $`H[x=b]` and subtract the charge from the budget using natural subtraction. We must check that a real mistake never calls for subtracting from zero on the records covered by the theorem.
-/

abbrev Reserve (X : Type) := Pool X × Nat

def predict (xs : List X) : Guess (Reserve X) X :=
  fun s x => treeTest xs s.2 (retain s.1 x true)

def revise (xs : List X) : Update (Reserve X) X :=
  fun s x b => (retain s.1 x b,
    s.2 - charge (predict xs s x) b)

/-!
*Lemma 8.2.* Assume the case list is complete and $`T_{k+1}(H)` is false. If the predictor errs at $`x` with true answer $`b`, then $`T_k(H[x=b])` is false.

*Proof.* If the answer is one and the one child had such a tree, the test would have returned one and the prediction would be correct. If the answer is zero, the wrong prediction is one, so the one child does have such a tree. Having one on the zero side as well would make $`x` a valid root for the forbidden depth. Both contradictions use the test at exactly the current budget.

*Lean.* wrongBranch.
-/

theorem wrongBranch (xs : List X) (all : listsAll xs)
    (hs : Pool X) (k : Nat) (x : X) (b : Bool)
    (h : ¬ splits (k+1) hs)
    (e : predict xs (hs,k) x ≠ b) :
    ¬ splits k (retain hs x b) := by
  intro t
  cases b
  · have yes : predict xs (hs,k) x = true := by
      cases he : predict xs (hs,k) x <;> grind
    exact h ⟨x,t,(testSpec xs all k _).mp yes⟩
  · exact e ((testSpec xs all k _).mpr t)

/-!
*Theorem 8.3.* With a complete case list and no tree of depth $`k+1` from $`H`, the proposed strategy started at $`(H,k)` makes at most $`k` mistakes on every realizable record.

*Proof.* Induct on record length, allowing both state components to vary. At an empty record the count is zero. For a leading observation the remaining record is realizable in the child pool by the recursive definition of the version space. If the prediction is correct, the budget stays fixed and the child cannot admit the forbidden depth by Lemma 7.1. Induction gives the claim with zero charge at this step.

If the prediction is wrong, Lemma 8.2 excludes depth $`k` in the child. Realizability supplies a survivor and in particular makes the child nonempty. Hence $`k` cannot be zero, since any nonempty pool admits depth zero. Write $`k=j+1`. The revised budget is $`j` and depth $`j+1` has just been excluded. Apply induction and add the one mistake at the present step. The total is at most $`j+1` as required.

*Lean.* livePool, budgetBound.
-/

theorem livePool (hs : Pool X) (ds : Data X)
    (p : possible hs ds) : splits 0 hs := by
  obtain ⟨f,hf⟩ := p
  exact ⟨f, ((versionMem hs ds f).mp hf).1⟩

theorem budgetBound (xs : List X) (all : listsAll xs)
    (hs : Pool X) (k : Nat) (h : ¬ splits (k+1) hs)
    (ds : Data X) (p : possible hs ds) :
    errors (predict xs) (revise xs) (hs,k) ds ≤ k := by
  induction ds generalizing hs k with
  | nil => simp [errors]
  | cons z ds ih =>
    obtain ⟨x,b⟩ := z
    have next : possible (retain hs x b) ds := p
    rw [errors]
    by_cases e : predict xs (hs,k) x = b
    · have no : ¬ splits (k+1) (retain hs x b) :=
        fun t => h (treeBefore hs x b _ t)
      have a := ih _ k no next
      simpa [revise, charge, e] using a
    · have no := wrongBranch xs all hs k x b h e
      cases k with
      | zero => exact (no (livePool _ ds next)).elim
      | succ j =>
        have a := ih _ j no next
        simp only [revise, charge, ite_eq_right e]
        simpa [Nat.add_comm] using
          Nat.add_le_add_left a 1

/-!
## Matching the adversary

*Corollary 8.4.* On a complete enumeration of cases, the absence of depth $`k+1` is equivalent to a budget of $`k` being valid for the proposed strategy. Furthermore any deterministic strategy meeting the budget on the same pool implies that our strategy also meets it.

*Proof.* The forward direction is Theorem 8.3. For the reverse direction use Corollary 7.4 with the proposed strategy itself. For the final comparison, start with the guarantee for the competitor, use Corollary 7.4 on its own state space, and invoke the forward direction for our strategy. Nothing needs to relate the internal representations of the two predictors.

*Lean.* exactBudget, matchCompetitor.
-/

theorem exactBudget (xs : List X) (all : listsAll xs)
    (hs : Pool X) (k : Nat) :
    (¬ splits (k+1) hs) ↔
    ∀ ds, possible hs ds →
      errors (predict xs) (revise xs) (hs,k) ds ≤ k :=
  ⟨budgetBound xs all hs k,
    noDeepTree (predict xs) (revise xs) (hs,k) hs k⟩

theorem matchCompetitor (xs : List X) (all : listsAll xs)
    (g : Guess S X) (u : Update S X) (s : S)
    (hs : Pool X) (k : Nat)
    (h : ∀ ds, possible hs ds → errors g u s ds ≤ k) :
    ∀ ds, possible hs ds →
      errors (predict xs) (revise xs) (hs,k) ds ≤ k :=
  budgetBound xs all hs k (noDeepTree g u s hs k h)

/-!
The exact comparison concerns a universal guarantee over realizable records. In an empirical study the researcher may instead be asked to compare the errors made by two predictors on a particular sequence of cases, with a fixed order and a fixed tie convention. That question would need a different conclusion, comparing two error counts inside the quantifier over records. The competitor enters our theorem only through a bound that works on every realizable record. Keep this distinction when interpreting a budget as a quality measure for an implemented predictor.

An additional design question concerns how to initialize the budget. Here the user supplies it. The equivalence makes a proposed budget testable by the tree procedure at one higher depth, but the theorem makes no claim about the running time of a search for the smallest working input.

## Exercises

*Exercise 8.1.* Show that changing the enumeration of all cases cannot change the prediction at a given state. Include lists with different numbers of repeated cases.

*Hint.* Identify both Boolean tests with a single proposition.

*Solution 8.1.* The same state and current case produce the same one child and the same depth. Each prediction equals true precisely when that child admits that depth by Lemma 8.1. The two Boolean values are equal because they have the same truth condition. This proves invariance of the answer at that state without making a claim about the cost of finding the answer.

*Lean.* samePrediction.
-/

theorem samePrediction (xs ys : List X)
    (a : listsAll xs) (b : listsAll ys)
    (s : Reserve X) (x : X) :
    predict xs s x = predict ys s x := by
  apply Bool.eq_iff_iff.mpr
  unfold predict
  rw [testSpec xs a, testSpec ys b]

/-!
*Exercise 8.2.* Suppose that at every case all rules in the pool giving a positive answer are equal as functions. Prove that the budget of one always suffices on a complete case enumeration, independently of the number of entries in the pool.

*Hint.* A complete tree of depth two would require a further split after the positive answer at its root.

*Solution 8.2.* Suppose such a tree exists. Use the positive child of its root and let $`y` be the question there. The two leaves supply two rules from the original pool that were positive at the root and disagree at $`y`. The assumed equality of functions forces them to agree at $`y`, a contradiction. Thus depth two is excluded, and Theorem 8.3 applies at budget one. The proof does not require an upper bound on multiplicities of the positive rules.

*Lean.* uniquePositiveDepth, oneEnough.
-/

def uniquePositive (hs : Pool X) : Prop :=
  ∀ x f g, f ∈ hs → g ∈ hs →
    f x = true → g x = true → f = g

theorem uniquePositiveDepth (hs : Pool X)
    (u : uniquePositive hs) : ¬ splits 2 hs := by
  rintro ⟨x,_,y,⟨f,hf⟩,⟨g,hg⟩⟩
  simp only [retainMem] at hf hg
  have e := u x f g hf.1.1 hg.1.1 hf.1.2 hg.1.2
  have a : f y = false := hf.2
  have b : g y = true := hg.2
  rw [e,b] at a
  contradiction

theorem oneEnough (xs : List X) (all : listsAll xs)
    (hs : Pool X) (u : uniquePositive hs)
    (ds : Data X) (p : possible hs ds) :
    errors (predict xs) (revise xs) (hs,1) ds ≤ 1 :=
  budgetBound xs all hs 1 (uniquePositiveDepth hs u) ds p

end X13.Online

/-!
# 9. The geometry of a learning update
-/

namespace X13.Dynamics

/-!
A learning rule often uses a large vector to make a single scalar prediction. What information survives that compression? In the next chapters we will control mistakes by comparing two scalars, the squared size of the current state and its inner product with a fixed comparator. The same arithmetic will later relate changes in a training objective to changes in a prediction. We start by developing a small library in which even the dimension is a variable.

Our convention for a vector is a function from natural numbers to rationals, together with the dimension supplied to each observation of it. Only the first $`d` coordinates count, beginning at index zero. This models padding without committing to a storage layout. Equality as functions is stronger than the equality relevant to the algorithm. We will express the latter by zero squared distance or by coordinate agreement on the measured prefix.

Write $`\langle x,y\rangle` for the sum of products on that prefix, $`Q(x)` for $`\langle x,x\rangle` and $`D(x,y)` for $`Q(x-y)`. We work throughout with squared quantities. In particular there is no square root operation in our vector library. Addition, subtraction and scaling are pointwise. Let $`0` denote the everywhere zero vector. Unless indicated otherwise a formula with several pairings uses a common dimension.

## Algebra of the observation
-/

abbrev Vec := Nat → Rat

def dot : Nat → Vec → Vec → Rat
  | 0, _, _ => 0
  | d + 1, x, y => dot d x y + x d * y d

def zeroV : Vec := fun _ => 0
def addV (x y : Vec) : Vec := fun i => x i + y i
def subV (x y : Vec) : Vec := fun i => x i - y i
def scale (a : Rat) (x : Vec) : Vec := fun i => a * x i
def sq (d : Nat) (x : Vec) := dot d x x
def dist (d : Nat) (x y : Vec) := sq d (subV x y)

variable (d : Nat) (x y z : Vec) (a b : Rat)

/-!
*Lemma 9.1.* The pairing is symmetric and linear in each argument. It vanishes on a zero argument. Every squared size is nonnegative. For either choice of sign,

$$`Q(x\pm y)=Q(x)\pm 2\langle x,y\rangle+Q(y),`

and $`Q(ax)=a^2Q(x)`.

*Proof.* In dimension zero each pairing is the empty sum. For the successor step, separate the last product and use the corresponding scalar law, either commutativity or distributivity, together with the induction hypothesis. This gives linearity in the first argument. Interchanging the slots gives the other version. For positivity the new contribution is a scalar square. When the coordinate is negative we take the product of its two negatives to certify the sign. Expand the two slots of each quadratic expression and combine the cross terms by symmetry.

*Lean.* dotSwap, dotAdd, dotSub, dotScale, dotZero, sqScale, sqAdd, sqSub, squarePos, sqPos.
-/

theorem dotSwap : dot d x y = dot d y x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [dot, dot, ih]; grind

theorem dotAdd :
    dot d (addV x y) z = dot d x z + dot d y z := by
  induction d with
  | zero => simp only [dot]; grind
  | succ d ih => simp only [dot, addV] at *; grind

theorem dotSub :
    dot d (subV x y) z = dot d x z - dot d y z := by
  induction d with
  | zero => simp only [dot]; grind
  | succ d ih => simp only [dot, subV] at *; grind

theorem dotScale :
    dot d (scale a x) y = a * dot d x y := by
  induction d with
  | zero => simp only [dot]; grind
  | succ d ih => simp only [dot, scale] at *; grind

theorem dotZero : dot d zeroV y = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [dot, ih]; unfold zeroV; grind

theorem sqScale : sq d (scale a x) = a * a * sq d x := by
  unfold sq
  rw [dotScale, dotSwap, dotScale]
  grind

theorem sqAdd :
    sq d (addV x y) =
    sq d x + 2 * dot d x y + sq d y := by
  unfold sq
  rw [dotAdd, dotSwap, dotAdd, dotSwap d y (addV x y),
    dotAdd, dotSwap d y x]
  grind

theorem sqSub :
    sq d (subV x y) =
    sq d x - 2 * dot d x y + sq d y := by
  unfold sq
  rw [dotSub, dotSwap, dotSub, dotSwap d y (subV x y),
    dotSub, dotSwap d y x]
  grind

theorem squarePos : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have hp := Rat.mul_nonneg hn hn
    grind

theorem sqPos : 0 ≤ sq d x := by
  unfold sq
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    rw [dot]
    have h := squarePos (x d)
    grind

/-!
*Lemma 9.2.* We have $`Q(x)=0` precisely when $`x_i=0` for every $`i<d`. In that case $`\langle x,y\rangle=0` for every $`y`.

*Proof.* Peel off the last square. Both the shorter sum and the square are nonnegative, so both must vanish. A rational with zero square is zero. Apply induction to the shorter prefix. Conversely, in any pairing against such an $`x` the last product is zero and induction removes all previous products. Specialize to $`y=x`.

*Lean.* sqPrefix, prefixDot, sqVanish, nullDot.
-/

theorem sqPrefix (h : sq d x = 0) :
    ∀ i, i < d → x i = 0 := by
  induction d with
  | zero => grind
  | succ d ih =>
    have hn := sqPos d x
    have ht := squarePos (x d)
    change sq d x + x d * x d = 0 at h
    have hz : x d * x d = 0 := by grind
    have he := Rat.mul_eq_zero.mp hz
    have hh := ih (by grind)
    grind

theorem prefixDot (h : ∀ i, i < d → x i = 0) :
    dot d x y = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [dot, ih (by grind), h d (by grind)]
    grind

theorem sqVanish :
    sq d x = 0 ↔ ∀ i, i < d → x i = 0 :=
  ⟨sqPrefix d x, prefixDot d x x⟩

theorem nullDot (h : sq d x = 0) : dot d x y = 0 :=
  prefixDot d x y (sqPrefix d x h)

/-!
## From vector geometry to scalar control

*Theorem 9.3.* For all rational vectors,

$$`\langle x,y\rangle^2\le Q(x)Q(y).`

*Proof.* Set $`p=\langle x,y\rangle` and $`q=Q(y)`. When $`q` vanishes, symmetry and Lemma 9.2 make the left side zero. Otherwise $`q>0`. Use the nonnegative squared size of $`qx-py`. The two cross terms together contribute $`-2qp^2` and the final term contributes $`p^2q`. Thus $`0\le q^2 Q(x)-qp^2`. Cancel exactly one positive factor $`q`. This choice of test vector avoids even a temporary division and makes the zero case visible.

*Lean.* scaledPair, cauchy.
-/

theorem scaledPair :
    dot d (scale a x) (scale b y) = a*b*dot d x y := by
  rw [dotScale, dotSwap, dotScale, dotSwap]
  grind

theorem cauchy :
    dot d x y * dot d x y ≤ sq d x * sq d y := by
  by_cases h : sq d y = 0
  · rw [dotSwap, nullDot d y x h, h]
    grind
  have hp : 0 < sq d y := by
    have := sqPos d y
    grind
  have hn := sqPos d
    (subV (scale (sq d y) x) (scale (dot d x y) y))
  rw [sqSub, sqScale, sqScale, scaledPair] at hn
  apply Rat.le_of_mul_le_mul_left _ hp
  grind

/-!
The distinction between size and alignment is central to the classical perceptron proof. For context, read the presentation of the mistake bounds in \[B-Per\] with the role of each geometric assumption in mind. Here the comparator need not be normalized. This leaves the scale of a separator available as an explicit variable in the next chapter.

## Exercises

*Exercise 9.1.* A measurement routine returns squared distances. Recover four times the pairing from the measured sizes of $`x+y` and $`x-y`. Then give a squared bound on the change of a linear prediction when its parameter moves from $`y` to $`x`, for an input $`z`.

*Hint.* Subtract the two expansions before invoking Cauchy–Schwarz.

*Solution 9.1.* The pure squares cancel and the two signed cross terms add, giving $`Q(x+y)-Q(x-y)=4\langle x,y\rangle`. For prediction, linearity makes the change $`\langle x-y,z\rangle`. Its square is at most $`D(x,y)Q(z)` by Theorem 9.3. Both formulas allow a singular measurement in which one or both measured sizes vanish.

*Lean.* polarization, predictionChange.
-/

theorem polarization :
    sq d (addV x y) - sq d (subV x y) =
    4 * dot d x y := by
  rw [sqAdd, sqSub]
  grind

theorem predictionChange :
    (dot d x z - dot d y z) * (dot d x z - dot d y z)
      ≤ dist d x y * sq d z := by
  rw [← dotSub]
  exact cauchy d (subV x y) z

/-!
*Exercise 9.2.* For a displacement $`az`, find the exact change in squared distance from a fixed comparator $`y`. Give a sufficient scalar test for the move to bring $`x` no farther from $`y`, assuming $`a\ge0`.

*Hint.* Expand around the old discrepancy vector. Keep the linear term signed until the final inequality.

*Solution 9.2.* Regroup the new discrepancy as $`(x-y)+az`. Expansion gives

$$`\begin{aligned} D(x+az,y)-D(x,y) &=2a(\langle x,z\rangle-\langle y,z\rangle)\\ &\quad +a^2Q(z). \end{aligned}`

If $`aQ(z)\le2(\langle y,z\rangle-\langle x,z\rangle)`, multiply this test by $`a` and substitute. The positive cost of moving is then covered by the linear decrease. This argument includes $`a=0` without division.

*Lean.* moveDistance, safeMove.
-/

theorem moveDistance :
    dist d (addV x (scale a z)) y =
      dist d x y + 2*a*(dot d x z - dot d y z)
      + a*a*sq d z := by
  have he : subV (addV x (scale a z)) y =
      addV (subV x y) (scale a z) := by
    funext i
    unfold subV addV
    grind
  unfold dist
  rw [he, sqAdd, sqScale, dotSwap, dotScale,
    dotSwap, dotSub]
  grind

theorem safeMove (ha : 0 ≤ a)
    (h : a * sq d z ≤ 2*(dot d y z - dot d x z)) :
    dist d (addV x (scale a z)) y ≤ dist d x y := by
  rw [moveDistance]
  have := Rat.mul_le_mul_of_nonneg_left h ha
  grind

/-!
*Exercise 9.3.* A line search returns a coefficient $`a` with $`\langle x,z\rangle=aQ(z)`. Verify the orthogonality of the residual $`x-az` and give a certificate of optimality against every alternative coefficient $`b`. Treat this as a problem of checking a proposed coefficient, without an existence assumption about the solver beyond the stated equation.

*Hint.* Use the coefficient equation twice, once to cancel the pairing and once to complete a scalar square.

*Solution 9.3.* The residual pairing against $`z` is $`\langle x,z\rangle-aQ(z)=0`. For another coefficient expand both squared residuals using Lemma 9.1. Subtraction removes $`Q(x)`. The remaining coefficient of $`Q(z)` after the substitution is $`b^2-2ab+a^2`, so

$$`Q(x-bz)=Q(x-az)+(b-a)^2Q(z).`

Both factors of the excess are nonnegative. This form separates the proposed normal equation from the effect of changing a coefficient. If the measured direction has zero size the certificate reports exactly zero excess for every choice, with no need to select a unique optimizer.

*Lean.* lineNormal, lineGap, lineBest.
-/

theorem lineNormal (h : dot d x z = a * sq d z) :
    dot d (subV x (scale a z)) z = 0 := by
  rw [dotSub, dotScale, h]
  unfold sq
  grind

theorem lineGap (h : dot d x z = a * sq d z) :
    sq d (subV x (scale b z)) =
    sq d (subV x (scale a z)) + (b-a)*(b-a)*sq d z := by
  rw [sqSub, sqSub, sqScale, sqScale, dotSwap,
    dotScale, dotSwap d z x, dotSwap d x (scale a z),
    dotScale, dotSwap d z x, h]
  grind

theorem lineBest (h : dot d x z = a * sq d z) :
    sq d (subV x (scale a z)) ≤
    sq d (subV x (scale b z)) := by
  rw [lineGap d x z a b h]
  have := Rat.mul_nonneg (squarePos (b-a)) (sqPos d z)
  grind

/-!
# 10. Counting mistakes without counting rounds

A binary linear classifier receives an input and a sign. We store their product as one signed example $`x`. Its score at state $`w` is the pairing $`\langle w,x\rangle`. Throughout this chapter a score of zero counts as a mistake, so a learner starting at zero has no special tie convention for the first example. On a mistake the state becomes $`w+x` and the counter increases by one. Otherwise both quantities remain unchanged.

Our stream is a list in reverse chronological order. The tail is the earlier history. Extending the stream means placing the newest example at the head. Thus induction on a list exposes exactly the most recent decision and allows the invariant to be stated directly about the result of a recursive computation. The state and the counter are computed together. We use a rational counter so that the progress inequalities need no conversions. Write $`w` and $`M` for its two outputs, with the stream implicit where there is no ambiguity.

## Two measurements of the same trajectory
-/

def train (d : Nat) : List Vec → Vec × Rat
  | [] => (zeroV, 0)
  | x :: xs =>
    let p := train d xs
    if dot d p.1 x ≤ 0 then (addV p.1 x, p.2+1)
    else p

variable (xs : List Vec) (u : Vec) (g R : Rat)

/-!
*Proposition 10.1.* For every stream, $`M\ge0`. If each example satisfies $`\langle x,u\rangle\ge g`, then $`\langle w,u\rangle\ge Mg`. Independently, if $`Q(x)\le R` throughout the stream, then $`Q(w)\le MR`.

*Proof.* All three assertions start at zero, using the zero pairing for the first measurement. A correct decision leaves every invariant unchanged. At an update the counter grows by one and the measurement against $`u` grows by $`\langle x,u\rangle`, which covers the required increment $`g`. In the size calculation the update costs

$$`2\langle w,x\rangle + Q(x)\le R`

with $`w` here denoting the state before the update. The decision rule itself supplies the sign of the cross term. Induction gives all three assertions, and no step of the progress argument requires $`g` to be positive.

*Lean.* countPos, progress, growth.
-/

theorem countPos : 0 ≤ (train d xs).2 := by
  induction xs with
  | nil => simp [train]
  | cons x xs ih =>
    simp only [train]
    split <;> grind

theorem progress
    (hm : ∀ x ∈ xs, g ≤ dot d x u) :
    (train d xs).2 * g ≤ dot d (train d xs).1 u := by
  induction xs with
  | nil => simp only [train, dotZero]; grind
  | cons x xs ih =>
    have ht := ih (fun v hv => hm v (by simp [hv]))
    have hx := hm x (by simp)
    simp only [train]
    split
    · simp only [dotAdd]; grind
    · exact ht

theorem growth
    (hr : ∀ x ∈ xs, sq d x ≤ R) :
    sq d (train d xs).1 ≤ (train d xs).2 * R := by
  induction xs with
  | nil => simp only [train, sq, dotZero]; grind
  | cons x xs ih =>
    have ht := ih (fun v hv => hr v (by simp [hv]))
    have hx := hr x (by simp)
    simp only [train]
    split
    · simp only [sqAdd]; grind
    · exact ht

/-!
*Theorem 10.2.* Suppose $`g>0`, $`R\ge0` and a single comparator $`u` satisfies $`\langle x,u\rangle\ge g` for every example, all of squared size at most $`R`. Then

$$`M g^2\le R Q(u).`

*Proof.* The lower bound on alignment is nonnegative. Squaring it preserves the ordering. Apply Theorem 9.3 and then multiply the size estimate from Proposition 10.1 by the nonnegative $`Q(u)`. Together these give

$$`(Mg)^2\le\langle w,u\rangle^2\le MRQ(u).`

For $`M>0` we cancel one factor $`M`. The remaining case has $`M=0`, and both $`R` and $`Q(u)` are nonnegative. This branch matters because the hypotheses about examples impose no conditions on an empty history.

*Lean.* squareOrder, mistakeBound.
-/

theorem squareOrder (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b := by
  have hb : 0 ≤ b := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hab ha
  have h2 := Rat.mul_le_mul_of_nonneg_right hab hb
  grind

theorem mistakeBound
    (hg : 0 < g) (hR : 0 ≤ R)
    (hm : ∀ x ∈ xs, g ≤ dot d x u)
    (hr : ∀ x ∈ xs, sq d x ≤ R) :
    (train d xs).2 * g * g ≤ R * sq d u := by
  have hc := countPos d xs
  have hu := sqPos d u
  by_cases h : 0 < (train d xs).2
  · have hp := progress d xs u g hm
    have hs := squareOrder _ _
      (Rat.mul_nonneg hc (by grind)) hp
    have hi := cauchy d (train d xs).1 u
    have hw := Rat.mul_le_mul_of_nonneg_right
      (growth d xs R hr) hu
    apply Rat.le_of_mul_le_mul_left _ h
    grind
  · have he : (train d xs).2 = 0 := by grind
    have hn := Rat.mul_nonneg hR hu
    rw [he]
    grind

/-!
The bound measures the cost of a chosen separator. Its assumptions are checked on the same sequence on which the algorithm runs. They do not assert anything about a future draw. The formulation allows repeated examples and comparisons after the run. For the distinction between separable and nonseparable analyses, see the survey and refinements in \[B-Per\]. The next exercise isolates where a comparison with a poor separator can still be useful.

*Figure 10. A perceptron update in a plane.*

Place the signed example at the end of the current state. The diagonal gives the updated state. The angle at the origin is not the margin appearing in the hypothesis.

## Exercises

*Exercise 10.1.* Drop the uniform margin assumption. Let $`H` accumulate $`\max(0,g-\langle x,u\rangle)` only at times when the learner updates. Derive an inequality involving $`M,g,H,R,Q(u)` without assuming that $`Mg-H` has either sign.

*Hint.* Keep the deficit in the progress invariant. Use a positive part just before squaring.

*Solution 10.1.* At an update the increase in alignment plus the new deficit is at least $`g`. Correct decisions contribute zero to both terms. Hence $`Mg-H\le\langle w,u\rangle`. If $`Mg-H` is nonnegative, square this inequality and use the same upper estimates as in the mistake bound. If it is negative, zero is a valid lower bound on the squared alignment. Thus under the radius condition,

$$`\max(0,Mg-H)^2\le MRQ(u).`

Charging only on updates makes this an observable, trajectory dependent comparison. A large deficit can render its left side zero.

*Lean.* deficitProgress, positiveSquare, deficitBound.
-/

def debt (d : Nat) (u : Vec) (g : Rat) :
    List Vec → Rat
  | [] => 0
  | x :: xs =>
    let H := debt d u g xs
    if dot d (train d xs).1 x ≤ 0 then
      H + max 0 (g - dot d x u)
    else H

theorem deficitProgress :
    (train d xs).2*g - debt d u g xs ≤
    dot d (train d xs).1 u := by
  induction xs with
  | nil => simp only [train, debt, dotZero]; grind
  | cons x xs ih =>
    simp only [train, debt]
    split
    · simp only [dotAdd]; grind
    · exact ih

theorem positiveSquare (h : a ≤ b) :
    max 0 a * max 0 a ≤ b * b := by
  by_cases ha : 0 ≤ a
  · have hs := squareOrder a b ha h
    have hm : max 0 a = a := by grind
    rw [hm]
    exact hs
  · have hm : max 0 a = 0 := by grind
    have hb := squarePos b
    rw [hm]
    grind

theorem deficitBound
    (hr : ∀ x ∈ xs, sq d x ≤ R) :
    let L := max 0 ((train d xs).2*g - debt d u g xs)
    L*L ≤ (train d xs).2*R*sq d u := by
  have hs := positiveSquare _ _
    (deficitProgress d xs u g)
  have hc := cauchy d (train d xs).1 u
  have hw := Rat.mul_le_mul_of_nonneg_right
    (growth d xs R hr) (sqPos d u)
  grind

/-!
*Exercise 10.2.* A stream consists of consecutive pairs $`x,-x`, always in that chronological order. Determine the final state and counter after $`k` such pairs. Include $`x=0` and arbitrary dimension.

*Hint.* First prove that a positive squared size is unnecessary for the second update.

*Solution 10.2.* The empty run returns zero state and zero count. Starting each pair at zero gives first score zero. After the first update the score on the opposite example is $`-Q(x)\le0`. Thus both examples trigger updates and their sum is the zero vector. The induction adds two mistakes per pair, returning the state to zero each time. The resulting counter is $`2k` even for an everywhere zero input. The convention on ties is essential to the trace.

*Lean.* pairTrace.
-/

def oppositePairs (x : Vec) : Nat → List Vec
  | 0 => []
  | k + 1 => scale (-1) x :: x :: oppositePairs x k

theorem pairTrace (k : Nat) :
    train d (oppositePairs x k) = (zeroV, 2*(k : Rat)) := by
  have h1 : addV zeroV x = x := by
    funext i
    unfold addV zeroV
    grind
  have h2 : addV x (scale (-1) x) = zeroV := by
    funext i
    unfold addV scale zeroV
    grind
  have h3 : dot d x (scale (-1) x) ≤ 0 := by
    rw [dotSwap, dotScale]
    have h := sqPos d x
    unfold sq at h
    grind
  induction k with
  | zero => simp [oppositePairs, train]
  | succ k ih =>
    simp only [oppositePairs, train, ih, dotZero,
      Rat.le_refl, ite_true, h1, h3, h2]
    congr 1
    grind

/-!
*Exercise 10.3.* A colleague proposes improving the certificate by multiplying the separator by a large positive scalar $`a`. Check precisely how both the hypotheses and the conclusion transform. Allow a comparator whose squared size differs from one. In your comparison leave the radius and the actual training history unchanged.

*Hint.* The quantity to audit is the entire inequality. Changing just the denominator in a margin ratio obscures the effect on the size term.

*Solution 10.3.* The original margin test gives $`g\le\langle x,u\rangle`. Multiply by $`a` and use symmetry and linearity to verify the new test for $`au` at level $`ag`. Its level is positive when the old one is positive. For any counter value $`M`, the inequality with the scaled data is

$$`a^2 Mg^2\le a^2 RQ(u).`

Cancellation preserves the direction because $`a^2>0`. The reverse implication multiplies by this same positive quantity. Consequently the certificate is equivalent before and after rescaling, including at equality. This is a useful distinction when comparing two candidate feature representations. A change in units of a proposed separator alone cannot tighten the conclusion.

*Lean.* scaleMargin, scaleCertificate.
-/

theorem scaleMargin (ha : 0 < a) (hg : 0 < g)
    (hm : ∀ x ∈ xs, g ≤ dot d x u) :
    0 < a*g ∧ ∀ x ∈ xs, a*g ≤ dot d x (scale a u) := by
  refine ⟨Rat.mul_pos ha hg, ?_⟩
  intro v hv
  rw [dotSwap, dotScale, dotSwap]
  exact Rat.mul_le_mul_of_nonneg_left (hm v hv) (by grind)

theorem scaleCertificate (ha : 0 < a) :
    b*(a*g)*(a*g) ≤ R*sq d (scale a u) ↔
    b*g*g ≤ R*sq d u := by
  rw [sqScale]
  have hp := Rat.mul_pos ha ha
  constructor
  · intro h
    apply Rat.le_of_mul_le_mul_left _ hp
    grind
  · intro h
    have := Rat.mul_le_mul_of_nonneg_left h
      (show 0 ≤ a*a by grind)
    grind

/-!
# 11. Paying for online hinge loss

What changes if a correct prediction carries a cost? A perfectly classified example can come arbitrarily close to the decision boundary in the score model. We now ask for a signed score of at least one and charge a linear penalty for the shortfall. This is an online experiment. Cost is assessed on the old state, before the update is allowed to use the example. A static comparator sees exactly the same inputs and keeps one vector for the whole experiment.

Define the hinge loss at $`w` by

$$`h_x(w)=\max(0,1-\langle w,x\rangle).`

With a fixed step $`t` the next state is $`w+tx` if $`\langle w,x\rangle<1`, and is $`w` otherwise. In particular the algorithm makes a definite choice at the corner of the hinge. We charge a movement budget $`Q(x)` only in the first case. Call this charge $`c_x(w)`. All examples are signed as in Chapter 10. No separator, radius bound or distribution on examples is built into the definitions.

## A local comparison
-/

def hinge (d : Nat) (w x : Vec) :=
  max 0 (1 - dot d w x)

def nextH (d : Nat) (a : Rat) (w x : Vec) :=
  if dot d w x < 1 then addV w (scale a x) else w

def charge (d : Nat) (w x : Vec) : Rat :=
  if dot d w x < 1 then sq d x else 0

/-!
*Lemma 11.1.* For $`t\ge0` and any comparator $`u`, the new state $`w'` satisfies

$$`\begin{aligned} &D(w',u)+2t(h_x(w)-h_x(u))\\ &\qquad\le D(w,u)+t^2 c_x(w). \end{aligned}`

*Proof.* When the update is active, the learner pays exactly $`1-\langle w,x\rangle` and the comparator pays at least $`1-\langle u,x\rangle`. The loss difference is therefore at most $`\langle u,x\rangle-\langle w,x\rangle`. After multiplication by $`2t` this upper bound cancels the linear term of the movement identity in Exercise 9.2. Only $`t^2Q(x)` remains. In the inactive case the learner pays zero and the comparator pays a nonnegative loss. No movement occurs and the charge vanishes. Both arguments remain valid at step zero.

*Lean.* activeHinge, quietHinge, localRegret.
-/

theorem activeHinge (h : dot d y x < 1) :
    hinge d y x - hinge d u x ≤ dot d u x - dot d y x := by
  unfold hinge
  grind

theorem quietHinge (h : ¬ dot d y x < 1) :
    hinge d y x - hinge d u x ≤ 0 := by
  unfold hinge
  grind

theorem localRegret (ht : 0 ≤ a) :
    dist d (nextH d a y x) u +
      2*a*(hinge d y x - hinge d u x) ≤
    dist d y u + a*a*charge d y x := by
  have hp : 0 ≤ 2*a := by grind
  unfold nextH charge
  split
  · next h =>
      rw [moveDistance]
      have hh := Rat.mul_le_mul_of_nonneg_left
        (activeHinge d x y u h) hp
      grind
  · next h =>
      have hh := Rat.mul_le_mul_of_nonneg_left
        (quietHinge d x y u h) hp
      grind

/-!
## A certificate for the full stream

We store a state, the accumulated loss $`L` and the accumulated charge $`C`. The comparator's loss $`L_u` is evaluated by a separate recursion. The initial state $`z` may be a warm start chosen in another experiment. As before, the newest example is the head. The quantity $`L-L_u` is the regret against $`u`. The comparison does not require computing the best static predictor.
-/

structure Online where
  state : Vec
  paid : Rat
  budget : Rat

def play (d : Nat) (a : Rat) (z : Vec) :
    List Vec → Online
  | [] => ⟨z, 0, 0⟩
  | x :: xs =>
    let p := play d a z xs
    ⟨nextH d a p.state x, p.paid + hinge d p.state x,
     p.budget + charge d p.state x⟩

def bench (d : Nat) (u : Vec) : List Vec → Rat
  | [] => 0
  | x :: xs => bench d u xs + hinge d u x

/-!
*Theorem 11.2.* For every finite stream and $`t\ge0`, the terminal state $`w` and totals returned by the run satisfy

$$`D(w,u)+2t(L-L_u)\le D(z,u)+t^2 C .`

Consequently the same upper bound applies to $`2t(L-L_u)` alone.

*Proof.* For the empty history the state equals $`z` and all costs vanish. Suppose the claim holds for the earlier history. Add Lemma 11.1 for the new example with the previous terminal state as its old state. Its initial squared distance cancels the terminal distance of the previous bound. The scalar increments combine into the new cumulative quantities by their three recursions. This proves the strengthened assertion. Drop the nonnegative final squared distance to obtain the second one.

*Lean.* ledger, regret.
-/

theorem ledger (ht : 0 ≤ a) :
    let p := play d a z xs
    dist d p.state u + 2*a*(p.paid - bench d u xs)
      ≤ dist d z u + a*a*p.budget := by
  induction xs with
  | nil => simp only [play, bench]; grind
  | cons x xs ih =>
    have hh := localRegret d x (play d a z xs).state a u ht
    simp only [play, bench]
    grind

theorem regret (ht : 0 ≤ a) :
    let p := play d a z xs
    2*a*(p.paid - bench d u xs)
      ≤ dist d z u + a*a*p.budget := by
  have h := ledger d z a xs u ht
  have hn : 0 ≤ dist d (play d a z xs).state u :=
    sqPos _ _
  grind

/-!
The final distance has strategic value. If the experiment continues, it becomes the potential available for the next block of rounds. Compare the use of distance in online convex programming \[B-OG\]. Here the domain is unrestricted, there is no projection step, and the loss and update are specified explicitly. The proof needs no calculus at the corner. Its conclusion concerns a finite sum of losses at changing states. Predictive performance on fresh inputs and performance of a single averaged state are separate questions.

*Figure 11. The hinge at unit score.*

On the declining segment a larger score reduces the loss. The local comparison must also handle equality at the join.

## Exercises

*Exercise 11.1.* Suppose the stream has length $`T` and every $`Q(x)\le R` with $`R\ge0`. Give a regret guarantee involving only $`T,R,t` and the initial squared distance to $`u`.

*Hint.* Bound the cost ledger by induction. The charge on an inactive example has its own sign requirement.

*Solution 11.1.* An active example adds $`Q(x)\le R`. An inactive one adds zero, also at most $`R`. Thus $`C\le TR` from the zero initial budget. Multiplication by the nonnegative $`t^2` and Theorem 11.2 give

$$`2t(L-L_u)\le D(z,u)+t^2 TR.`

The cost of ignoring activity appears in the use of the full stream length. The inequality is useful for positive $`t`, though the formal statement allows zero.

*Lean.* budgetBound, uniformRegret.
-/

theorem budgetBound (hR : 0 ≤ R)
    (h : ∀ x ∈ xs, sq d x ≤ R) :
    (play d a z xs).budget ≤ (xs.length : Rat)*R := by
  induction xs with
  | nil => simp [play]
  | cons x xs ih =>
    have ht := ih (fun v hv => h v (by simp [hv]))
    have hx := h x (by simp)
    simp only [play, List.length_cons, charge]
    split <;> grind

theorem uniformRegret (ht : 0 ≤ a) (hR : 0 ≤ R)
    (h : ∀ x ∈ xs, sq d x ≤ R) :
    2*a*((play d a z xs).paid - bench d u xs) ≤
    dist d z u + a*a*((xs.length : Rat)*R) := by
  have hr := regret d z a xs u ht
  have hc := Rat.mul_le_mul_of_nonneg_left
    (budgetBound d z a xs R hR h) (squarePos a)
  grind

/-!
*Exercise 11.2.* Suppose a positive rational $`t` has been chosen and a number $`B` satisfies $`D(z,u)\le tB` and $`tC\le B`. Show that the regret is at most $`B`. Construct a specialization for any positive rational $`k` with $`kt=1`, $`D(z,u)\le1` and $`C\le k^2`.

*Hint.* Verify the two terms of the bound separately before canceling a common factor.

*Solution 11.2.* Multiplying $`tC\le B` by $`t` shows that the movement term is at most $`tB`. The initial potential has the same bound. Thus $`2t(L-L_u)\le2tB`, and positive cancellation finishes. In the specialization take $`B=k`. The relation $`kt=1` verifies the initial bound, and multiplication of $`C\le k^2` by $`t` gives $`tC\le k`. This tuning certificate is conditional on a budget. One can check it retrospectively, or use the preceding exercise to supply a budget before the run.

*Lean.* balancedRegret, tunedRegret.
-/

theorem balancedRegret (ht : 0 < a)
    (hz : dist d z u ≤ a*b)
    (hc : a*(play d a z xs).budget ≤ b) :
    (play d a z xs).paid - bench d u xs ≤ b := by
  have hn : 0 ≤ a := by grind
  have hr := regret d z a xs u hn
  have hm := Rat.mul_le_mul_of_nonneg_left hc hn
  apply Rat.le_of_mul_le_mul_left _
    (show 0 < 2*a by grind)
  grind

theorem tunedRegret (ht : 0 < a)
    (he : b*a = 1) (hz : dist d z u ≤ 1)
    (hc : (play d a z xs).budget ≤ b*b) :
    (play d a z xs).paid - bench d u xs ≤ b := by
  apply balancedRegret d z a b xs u ht
  · grind
  · have h := Rat.mul_le_mul_of_nonneg_left hc
      (show 0 ≤ a by grind)
    have he' : a*(b*b) = b := by
      have hh := congrArg (fun q => q*b) he
      grind
    grind

/-!
*Exercise 11.3.* Suppose the comparator has signed score at least one on every example. Convert the bound on regret into a bound on the learner's own cumulative loss. Then analyze an entire run initialized at this comparator. Is the conclusion at that start sensitive to the sign of the step?

*Hint.* Distinguish an inequality derived from Theorem 11.2 from a direct evaluation of the two recursions. The equality case at the hinge matters in the latter.

*Solution 11.3.* Each comparator loss is zero because the shortfall is nonpositive. Induction gives $`L_u=0`, so for $`t\ge0` the regret inequality becomes $`2tL\le D(z,u)+t^2 C`. Starting at $`u` gives more information. Assume the earlier run has returned $`u` with zero payment and zero charge. At the next example the update test fails even at exact equality. The new charge and payment both vanish, leaving all three outputs unchanged. The initial triple already has these values, so the same result holds over the full stream for any step, including a negative one.

*Lean.* perfectBench, paidBound, stationaryPlay.
-/

theorem perfectBench
    (h : ∀ x ∈ xs, 1 ≤ dot d u x) :
    bench d u xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun v hv => h v (by simp [hv]))
    have hx := h x (by simp)
    rw [bench, ht]
    unfold hinge
    grind

theorem paidBound (ht : 0 ≤ a)
    (h : ∀ x ∈ xs, 1 ≤ dot d u x) :
    2*a*(play d a z xs).paid ≤
    dist d z u + a*a*(play d a z xs).budget := by
  have hr := regret d z a xs u ht
  rw [perfectBench d xs u h] at hr
  grind

theorem stationaryPlay
    (h : ∀ x ∈ xs, 1 ≤ dot d u x) :
    play d a u xs = ⟨u, 0, 0⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun v hv => h v (by simp [hv]))
    have hx := h x (by simp)
    simp only [play, ht, nextH, hinge, charge]
    grind

/-!
# 12. Normal equations as exact certificates

We leave the stream model for a fixed design. Each observation now has a response in the rational field, and the objective charges squared error. A solver may be based on elimination, an iterative process, or a learned map from data to parameters. We want a common test for its answer. In particular we want to know what failure of the test tells us. A useful certificate should let us exhibit a better parameter when the test fails.

A design $`X` is a family of rows. Read the first $`m` rows and the first $`d` entries in each. The parameter $`w` lives in dimension $`d`, the response $`y` in dimension $`m`. The forward map $`Xw` evaluates one pairing per row. The backward map $`X^\top r` pairs an observation vector $`r` with each column. The implicit dimensions of these maps will always be the ones determined by the stated design. Define

$$`\begin{aligned} r(w)&=Xw-y,\\ F(w)&=Q(r(w)),\\ G(w)&=X^\top r(w). \end{aligned}`

We use $`G` as the gradient convention for half the objective. We work directly with the coefficient of the linear term of a finite increment. The normal equations ask for $`G(w)` to vanish on the measured prefix.

## Moving a pairing across a design
-/

abbrev Mat := Nat → Vec

def evalX (X : Mat) (d : Nat) (w : Vec) : Vec :=
  fun i => dot d (X i) w

def back (X : Mat) (m : Nat) (r : Vec) : Vec :=
  fun j => dot m r (fun i => X i j)

def resid (X : Mat) (d : Nat) (y w : Vec) :=
  subV (evalX X d w) y

def loss (X : Mat) (m d : Nat) (y w : Vec) :=
  sq m (resid X d y w)

def grad (X : Mat) (m d : Nat) (y w : Vec) :=
  back X m (resid X d y w)

variable (m : Nat) (X : Mat) (w : Vec) (t : Rat)

/-!
*Lemma 12.1.* For every observation vector $`r` and parameter $`u`,

$$`\langle r,Xu\rangle=\langle X^\top r,u\rangle.`

The forward map preserves scaling and differences.

*Proof.* Induct on the row count. With no rows the backward map vanishes and the left pairing is empty. Adding row $`m` adds $`r_m\langle X_m,u\rangle` on the left. On the right it adds $`r_m X_{mj}` to each backward coordinate before multiplication by $`u_j`. Induct over the columns to distribute this contribution. Each successor step matches the new terms by scalar distributivity. For scaling and differences apply the pairing laws of Chapter 9 separately to each row.

*Lean.* pairing, evalScale, evalSub.
-/

theorem pairing :
    dot m x (evalX X d u) = dot d (back X m x) u := by
  induction m with
  | zero =>
    unfold back
    simp only [dot]
    induction d with
    | zero => rfl
    | succ d ih => rw [dot, ← ih]; grind
  | succ m ih =>
    rw [dot, ih]
    clear ih
    unfold evalX back
    simp only [dot]
    induction d with
    | zero => simp only [dot]; grind
    | succ d ihd =>
      simp only [dot] at *
      grind

theorem evalScale :
    evalX X d (scale a u) = scale a (evalX X d u) := by
  funext i
  change dot d (X i) (scale a u) = a * dot d (X i) u
  rw [dotSwap, dotScale, dotSwap]

theorem evalSub :
    evalX X d (subV w u) =
    subV (evalX X d w) (evalX X d u) := by
  funext i
  unfold evalX subV
  change dot d (X i) (subV w u) = _
  rw [dotSwap, dotSub, dotSwap d w, dotSwap d u]

/-!
*Proposition 12.2.* With $`v=u-w`, the exact comparison is

$$`F(u)=F(w)+2\langle G(w),v\rangle+Q(Xv).`

*Proof.* The residual at $`u` equals the old residual plus $`Xv`, by the difference identity. Expand its squared size and move the design in the cross term by Lemma 12.1. The pure increment appears with a positive sign. This exact remainder will also supply a step size test in Chapter 13.

*Lean.* residualShift, lossGap.
-/

theorem residualShift :
    resid X d y u = addV (resid X d y w)
      (evalX X d (subV u w)) := by
  rw [evalSub]
  funext i
  unfold resid addV subV
  grind

theorem lossGap :
    loss X m d y u = loss X m d y w +
    2*dot d (grad X m d y w) (subV u w) +
    sq m (evalX X d (subV u w)) := by
  unfold loss grad
  rw [residualShift d y u X w, sqAdd, pairing]

/-!
## A converse by explicit improvement

*Theorem 12.3.* A parameter $`w` minimizes $`F` over all rational vectors if and only if $`Q(G(w))=0`. When the normal equations hold the excess of $`u` is exactly $`Q(X(u-w))`.

*Proof.* In the stationary case the inner product in Proposition 12.2 vanishes by Lemma 9.2. The remaining term is nonnegative.

Conversely, write $`g=G(w)`, $`q=Q(g)` and $`c=Q(Xg)`. Along the direction $`-g` the loss at $`w-tg` is $`F(w)-2tq+t^2 c`. Suppose $`q\ne0`. Choose the rational scalar $`t=q/(c+1)`. The denominator is positive and $`t(c+1)=q`, so $`t\ne0`. Substitution gives a strict improvement of $`t^2(c+2)>0`. This contradicts global minimality. The construction avoids a compactness argument and requires no assumption that the design has full column rank.

*Lean.* normalGap, stepShift, stepLoss, strictStep, optimalNormal.
-/

theorem normalGap (h : sq d (grad X m d y w) = 0) :
    loss X m d y u = loss X m d y w +
      sq m (evalX X d (subV u w)) := by
  rw [lossGap d y u m X w, nullDot _ _ _ h]
  grind

def step (X : Mat) (m d : Nat) (y w : Vec) (t : Rat) :=
  subV w (scale t (grad X m d y w))

theorem stepShift :
    subV (step X m d y w t) w =
    scale (-t) (grad X m d y w) := by
  funext i
  unfold step subV scale
  grind

theorem stepLoss :
    let g := grad X m d y w
    loss X m d y (step X m d y w t) =
      loss X m d y w - 2*t*sq d g +
      t*t*sq m (evalX X d g) := by
  rw [lossGap d y _ m X w, stepShift, evalScale,
    sqScale, dotSwap, dotScale]
  unfold sq
  grind

theorem strictStep (h : a ≠ 0) (hb : 0 ≤ b) :
    let p := a / (b+1)
    0 < 2*p*a - p*p*b := by
  let p := a / (b+1)
  have he : p*(b+1) = a :=
    Rat.div_mul_cancel (by grind)
  have hp : p ≠ 0 := by grind
  have hs : 0 < p*p := by
    have hn := squarePos p
    have hm : p*p ≠ 0 := fun e =>
      (Rat.mul_eq_zero.mp e).elim hp hp
    grind
  have hx := Rat.mul_pos hs (show 0 < b+2 by grind)
  have hq := congrArg (fun v => p*v) he
  grind

theorem optimalNormal :
    (∀ u, loss X m d y w ≤ loss X m d y u) ↔
    sq d (grad X m d y w) = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    let g := grad X m d y w
    let c := sq m (evalX X d g)
    let p := sq d g / (c+1)
    have hh := h (step X m d y w p)
    rw [stepLoss] at hh
    have hs := strictStep _ c hn (sqPos _ _)
    grind
  · intro h u
    rw [normalGap d y u m X w h]
    have := sqPos m (evalX X d (subV u w))
    grind

/-!
The theorem checks optimality of a supplied candidate. Construction of a minimizer and the numerical conditioning of that construction have different requirements. For the relationship to matrix factorizations and the usual derivation of least squares see \[B-LS\]. Our implementation uses exact sums of rational products. A floating point evaluation of the same expressions would require additional error estimates before one could interpret a computed zero as evidence for the normal equations.

*Figure 12. The normal equation in prediction space.*

The horizontal line represents attainable predictions along a direction. The vertical segment illustrates the residual at a fit satisfying the normal equation.

## Exercises

*Exercise 12.1.* Two solvers return $`u` and $`w`, each satisfying the normal equations. Must their fitted values agree on every measured row? Formulate the strongest conclusion available directly from the gap identity.

*Hint.* Use one equation to obtain the gap and the other to control its sign.

*Solution 12.1.* Optimality of $`u` gives $`F(u)\le F(w)`. The identity at $`w` gives the opposite order, with difference $`Q(X(u-w))`. This nonnegative difference must vanish. The forward map preserves differences, so the squared distance of the predictions is zero. Lemma 9.2 then gives coordinate agreement for all $`i<m`. No identification of the parameter coordinates is required.

*Lean.* sameFit, sameRows.
-/

theorem sameFit (hu : sq d (grad X m d y u) = 0)
    (hw : sq d (grad X m d y w) = 0) :
    dist m (evalX X d u) (evalX X d w) = 0 := by
  have h := (optimalNormal d y m X u).mpr hu w
  rw [normalGap d y u m X w hw, evalSub] at h
  unfold dist
  have := sqPos m (subV (evalX X d u) (evalX X d w))
  grind

theorem sameRows (hu : sq d (grad X m d y u) = 0)
    (hw : sq d (grad X m d y w) = 0)
    (i : Nat) (hi : i < m) :
    evalX X d u i = evalX X d w i := by
  have h := sqPrefix m _ (sameFit d y u m X w hu hw) i hi
  unfold subV at h
  grind

/-!
*Exercise 12.2.* A solver reports a nonzero residual. Design a test using a direction $`u` which can reveal a problem with the solution even when the residual size alone is inconclusive. Show that every minimizer passes it.

*Hint.* Compare against the fitted vector $`Xu` instead of testing individual residual coordinates.

*Solution 12.2.* Compute $`\langle r(w),Xu\rangle`. At a minimizer Theorem 12.3 ensures the squared size of the backward residual is zero. Lemma 12.1 moves the design to the residual and Lemma 9.2 then makes the pairing zero. Consequently a nonzero result for even one direction rules out optimality. The test uses the column space of the design and imposes no requirement to interpolate the responses exactly.

*Lean.* residualTest.
-/

theorem residualTest
    (h : ∀ v, loss X m d y w ≤ loss X m d y v) :
    dot m (resid X d y w) (evalX X d u) = 0 := by
  rw [pairing]
  exact nullDot d _ _ ((optimalNormal d y m X w).mp h)

/-!
*Exercise 12.3.* Suppose a proposed pair of parameters satisfies $`Q(X(u-w))=0`. Show that their losses coincide for every possible response vector. If the parameters disagree on at least one measured coordinate and either is optimal, explain exactly what fails to be unique. As an intermediate step identify every design direction against which the backward map must pair to zero.

*Hint.* Use the pairing identity even when the old residual is far from stationary. Zero squared size of a forward image does not require zero squared size of its preimage in this argument.

*Solution 12.3.* For any vector $`v` with $`Q(Xv)=0` and any observation vector $`r`, we have

$$`\langle X^\top r,v\rangle=\langle Xv,r\rangle=0.`

Use $`r=r(w)` and $`v=u-w`. The linear term in the exact comparison vanishes by this orthogonality, while the quadratic term is zero by assumption. This gives equality of the losses independently of optimality. If one loss is minimal the other is as well, by substitution in the defining comparison against every candidate. A disagreement in the parameter coordinates therefore witnesses nonuniqueness of the parameter. The fitted values remain identified by Exercise 12.1.

*Lean.* backNull, invisibleShift, invisibleMin.
-/

theorem backNull (h : sq m (evalX X d u) = 0) :
    dot d (back X m x) u = 0 := by
  rw [← pairing, dotSwap, nullDot _ _ _ h]

theorem invisibleShift
    (h : sq m (evalX X d (subV u w)) = 0) :
    loss X m d y u = loss X m d y w := by
  rw [lossGap d y u m X w, h]
  unfold grad
  rw [backNull _ _ _ _ _ h]
  grind

theorem invisibleMin
    (h : sq m (evalX X d (subV u w)) = 0)
    (ho : ∀ v, loss X m d y w ≤ loss X m d y v) :
    ∀ v, loss X m d y u ≤ loss X m d y v := by
  rw [invisibleShift d y u m X w h]
  exact ho

/-!
# 13. Last-iterate bounds from a step certificate

The normal equations give a way to audit a proposed terminal state. How can we certify the quality of an intermediate one? For a fixed design we now run the iteration

$$`w_{k+1}=w_k-tG(w_k),\qquad w_0=z.`

We ask for a comparison against any $`u`, without averaging the iterates or assuming that the minimizer is unique. The step $`t` is a nonnegative rational. Our certificate for it is a quantified inequality on the design,

$$`tQ(Xv)\le Q(v)\quad\text{for every }v.`

Call such a step admissible, with nonnegativity always supplied separately. The inequality refers to all directions because the next one depends on the current state. We will also reduce this test to a single scalar check in the exercises.

The progress estimate will use two different potentials. Loss decrease controls the cost of movement. Squared distance to the comparator pays for the difference in losses. Neither potential is discarded until the final comparison. For a broader treatment of sharp constants for smooth optimization, see \[B-GD\]. Our aim is a verifiable finite certificate for quadratic losses, without a sharpness claim.

## Accounting for the gradient
-/

def admissible (X : Mat) (m d : Nat) (t : Rat) :=
  ∀ v, t * sq m (evalX X d v) ≤ sq d v

def iter (X : Mat) (m d : Nat) (y z : Vec) (t : Rat) :
    Nat → Vec
  | 0 => z
  | k+1 => step X m d y (iter X m d y z t k) t

/-!
*Proposition 13.1.* For an admissible $`t\ge0`, let $`g=G(w)` and $`w'=w-tg`. Then

$$`F(w')+tQ(g)\le F(w).`

In particular loss is nonincreasing along the run.

*Proof.* The exact loss formula of Chapter 12 gives the linear decrease $`2tQ(g)` and the quadratic cost $`t^2 Q(Xg)`. Admissibility at $`v=g` multiplied by $`t` bounds the latter by $`tQ(g)`. Subtract to obtain the displayed estimate. The extra term on the left is nonnegative, giving the order of consecutive loss values.

*Lean.* descent, lossOrder.
-/

theorem descent (ht : 0 ≤ t)
    (h : admissible X m d t) :
    loss X m d y (step X m d y w t) +
      t*sq d (grad X m d y w) ≤ loss X m d y w := by
  have hh := Rat.mul_le_mul_of_nonneg_left
    (h (grad X m d y w)) ht
  rw [stepLoss]
  grind

theorem lossOrder (ht : 0 ≤ t)
    (h : admissible X m d t) :
    loss X m d y (step X m d y w t) ≤
    loss X m d y w := by
  have hd := descent d y m X w t ht h
  have hn := Rat.mul_nonneg ht (sqPos d (grad X m d y w))
  grind

/-!
*Lemma 13.2.* Under the same conditions, for every comparator $`u`,

$$`\begin{aligned} D(w',u)&+t(F(w')-F(u))\\ &+tQ(X(u-w))\le D(w,u). \end{aligned}`

*Proof.* Expand the new discrepancy as the old discrepancy minus $`tg`. The change in distance is $`2t\langle g,u-w\rangle+t^2Q(g)`. In the first term substitute the comparison of Proposition 12.2. This gives

$$`\begin{aligned} D(w',u)-D(w,u) &=t(F(u)-F(w))\\ &\quad-tQ(X(u-w))+t^2Q(g). \end{aligned}`

Use Proposition 13.1 multiplied by $`t` to absorb the last term into the difference between the old and new losses. Keeping the negative forward discrepancy gives the claimed inequality.

*Lean.* stepDistance, compareStep.
-/

theorem stepDistance :
    let g := grad X m d y w
    dist d (step X m d y w t) u =
    dist d w u + 2*t*dot d g (subV u w) +
    t*t*sq d g := by
  let g := grad X m d y w
  have he : step X m d y w t = addV w (scale (-t) g) := by
    funext i
    unfold step addV subV scale g
    grind
  dsimp only
  rw [he, moveDistance, dotSwap d (grad X m d y w), dotSub]
  grind

theorem compareStep (ht : 0 ≤ t)
    (h : admissible X m d t) :
    let v := step X m d y w t
    dist d v u + t*(loss X m d y v - loss X m d y u)
      + t*sq m (evalX X d (subV u w)) ≤ dist d w u := by
  have hd := Rat.mul_le_mul_of_nonneg_left
    (descent d y m X w t ht h) ht
  have he := congrArg (fun a => t*a) (lossGap d y u m X w)
  have hs := stepDistance d y u m X w t
  grind

/-!
## Keeping the last state

*Theorem 13.3.* Every iterate at an admissible $`t\ge0` satisfies

$$`D(w_k,u)+kt(F(w_k)-F(u))\le D(z,u).`

The loss term alone is bounded by the same initial distance.

*Proof.* At $`k=0` the distance is the initial one. For the induction step first replace $`F(w_k)` in the induction hypothesis by $`F(w_{k+1})`, using monotonicity and $`kt\ge0`. Apply Lemma 13.2 from $`w_k` and drop its nonnegative forward term. Adding gives one more copy of the same new loss difference, with coefficient $`t`, and replaces the old distance by the new one. This produces the coefficient $`(k+1)t` without choosing a best index. Finally $`D(w_k,u)\ge0`.

*Lean.* lastIterate, lastLoss.
-/

theorem lastIterate (k : Nat) (ht : 0 ≤ t)
    (h : admissible X m d t) :
    let v := iter X m d y z t k
    dist d v u + (k : Rat)*t*
      (loss X m d y v - loss X m d y u) ≤ dist d z u := by
  induction k with
  | zero => simp only [iter]; grind
  | succ k ih =>
    let w := iter X m d y z t k
    have hd := compareStep d y u m X w t ht h
    have hn := Rat.mul_nonneg ht
      (sqPos m (evalX X d (subV u w)))
    have hk : 0 ≤ (k : Rat)*t :=
      Rat.mul_nonneg Rat.natCast_nonneg ht
    have hm := Rat.mul_le_mul_of_nonneg_left
      (lossOrder d y m X w t ht h) hk
    simp only [iter]
    grind

theorem lastLoss (k : Nat) (ht : 0 ≤ t)
    (h : admissible X m d t) :
    (k : Rat)*t*(loss X m d y (iter X m d y z t k) -
      loss X m d y u) ≤ dist d z u := by
  have hd := lastIterate d y z u m X t k ht h
  have hn : 0 ≤ dist d (iter X m d y z t k) u :=
    sqPos _ _
  grind

/-!
*Figure 13. Two roles in a descent argument.*

The objective and the distance to a comparator play different roles in a telescoping proof. The drawings are schematic. Use the inequalities in Lemma 13.2 to determine which quantities are controlled for a given comparator.

## Exercises

*Exercise 13.1.* Define $`B` as the sum of the squared sizes of all measured rows. Give a sufficient condition for admissibility involving only $`t` and $`B`. Avoid forming a Gram matrix or dividing by $`B`.

*Hint.* Sum a scalar inequality for the prediction on each row. The dimension of the observation space can be zero.

*Solution 13.1.* By Cauchy–Schwarz, the squared prediction on row $`i` is at most $`Q(X_i)Q(v)`. Induct on the row count starting with the empty sum. Adding the new inequality gives $`Q(Xv)\le BQ(v)`. For $`t\ge0` multiply by $`t`. If $`tB\le1`, multiplication of this scalar condition by $`Q(v)\ge0` proves $`tQ(Xv)\le Q(v)`. The test is conservative since it uses a separate upper estimate for each row. It is valid also for the zero design.

*Lean.* designBound, rowCertificate.
-/

def rowSum (X : Mat) (d : Nat) : Nat → Rat
  | 0 => 0
  | m+1 => rowSum X d m + sq d (X m)

theorem designBound :
    sq m (evalX X d u) ≤ rowSum X d m * sq d u := by
  induction m with
  | zero => simp only [sq, dot, rowSum]; grind
  | succ m ih =>
    change sq m (evalX X d u) +
      dot d (X m) u * dot d (X m) u ≤ _
    rw [rowSum]
    have := cauchy d (X m) u
    grind

theorem rowCertificate (ht : 0 ≤ t)
    (h : t * rowSum X d m ≤ 1) :
    admissible X m d t := by
  intro v
  have hs := Rat.mul_le_mul_of_nonneg_left
    (designBound d v m X) ht
  have hu := Rat.mul_le_mul_of_nonneg_right h (sqPos d v)
  grind

/-!
*Exercise 13.2.* Suppose $`u` satisfies the normal equations. Derive a bound on squared prediction discrepancy after $`k` steps. Then give a one-step parameter contraction test assuming a lower bound on the forward discrepancy in just the current direction $`u-w`.

*Hint.* In Lemma 13.2 the loss difference at the new point can be discarded when the comparator is optimal. The old forward term can be more useful than the one usually retained.

*Solution 13.2.* Theorem 12.3 identifies the loss difference in Theorem 13.3 with $`Q(X(w_k-u))`, the squared distance of the fitted values. Thus this distance multiplied by $`kt` is at most $`D(z,u)`. For the second assertion use the optimality of $`u` to drop the new loss difference in Lemma 13.2. If $`\mu D(w,u)\le Q(X(u-w))`, then

$$`D(w',u)\le(1-t\mu)D(w,u).`

The conclusion is a contraction estimate when $`0<t\mu\le1`. We have imposed the lower bound in a single direction. A proof for an entire run would have to supply it at every visited state.

*Lean.* fitRate, localContraction.
-/

theorem fitRate (k : Nat) (ht : 0 ≤ t)
    (h : admissible X m d t)
    (hu : sq d (grad X m d y u) = 0) :
    (k : Rat)*t*dist m (evalX X d (iter X m d y z t k))
      (evalX X d u) ≤ dist d z u := by
  have hl := lastLoss d y z u m X t k ht h
  rw [normalGap d y _ m X u hu, evalSub] at hl
  unfold dist at *
  grind

theorem localContraction (ht : 0 ≤ t)
    (h : admissible X m d t)
    (hu : sq d (grad X m d y u) = 0)
    (hm : a*dist d w u ≤ sq m (evalX X d (subV u w))) :
    dist d (step X m d y w t) u ≤
      (1-t*a)*dist d w u := by
  have hd := compareStep d y u m X w t ht h
  have hm' := Rat.mul_le_mul_of_nonneg_left hm ht
  have hg := (optimalNormal d y m X u).mpr hu
  have hs := Rat.mul_le_mul_of_nonneg_left
    (hg (step X m d y w t)) ht
  grind

/-!
*Exercise 13.3.* Investigate the step test on a single observation with one measured feature, both design entry and initial parameter equal to one, and response zero. Show that step two fails admissibility and that the loss stays exactly one for every iteration count. Check also what happens to the measured parameter at step one. For simplicity represent the design and initial parameter by constant functions on all padded coordinates.

*Hint.* First compute the update on coordinate zero for any current parameter and any step. Then prove loss invariance at step two as a separate claim.

*Solution 13.3.* With this design the fitted value and the measured gradient are both $`w_0`, where here the subscript denotes a coordinate. The update gives $`(1-t)w_0`. At step one this coordinate vanishes. At step two it changes sign, preserving its square, which is the entire loss. Induction from the initial value one gives unit loss forever. Admissibility at step two would require $`2\le1` upon testing the initial vector. This example shows why merely making the step positive cannot guarantee progress. It does not identify the largest safe step for any class of problems.

*Lean.* scalarUpdate, unitUpdate, failedTest, scalarLoss, alternatingLoss.
-/

def ones : Vec := fun _ => 1
def scalarMat : Mat := fun _ => ones

theorem scalarUpdate :
    step scalarMat 1 1 zeroV w t 0 = (1-t)*w 0 := by
  simp only [step, subV, scale, grad, back, resid,
    evalX, dot, zeroV, scalarMat, ones]
  grind

theorem unitUpdate :
    step scalarMat 1 1 zeroV w 1 0 = 0 := by
  rw [scalarUpdate]
  grind

theorem failedTest : ¬ admissible scalarMat 1 1 2 := by
  intro h
  have hh := h ones
  simp only [sq, dot, evalX, scalarMat, ones] at hh
  grind

theorem scalarLoss :
    loss scalarMat 1 1 zeroV w = w 0 * w 0 := by
  simp only [loss, sq, dot, resid, subV, evalX,
    scalarMat, ones, zeroV]
  grind

theorem alternatingLoss (k : Nat) :
    loss scalarMat 1 1 zeroV
      (iter scalarMat 1 1 zeroV ones 2 k) = 1 := by
  induction k with
  | zero =>
    rw [iter, scalarLoss]
    unfold ones
    grind
  | succ k ih =>
    rw [iter, scalarLoss, scalarUpdate]
    rw [scalarLoss] at ih
    grind

/-!
# 14. Ridge regression under response perturbations

A fitted value may be determined uniquely even when the coefficient vector is ambiguous. We now charge for squared parameter size. For a scalar $`\lambda` define

$$`\begin{aligned} J_y(w)&=Q(Xw-y)+\lambda Q(w),\\ G_\lambda(w)&=X^\top(Xw-y)+\lambda w . \end{aligned}`

A ridge certificate is the assertion $`Q(G_\lambda(w))=0`. The response subscript will be left implicit when we work with a single fit. There is no division by sample count in $`J`. This choice matters when interpreting the size of $`\lambda`.

The central question is how two certified answers differ when the responses change and the design stays fixed. We want a statement uniform in the supplied certificates, including badly conditioned designs. The notion of stability here is deterministic sensitivity. For the role of algorithmic stability in generalization theory see \[B-Stab\]. We do not replace a row of features, draw a test point at random, or infer a bound on population risk in this chapter.

## A quadratic penalty
-/

def ridge (X : Mat) (m d : Nat) (y w : Vec) (a : Rat) :=
  loss X m d y w + a * sq d w

def certified (X : Mat) (m d : Nat) (y w : Vec)
    (a : Rat) :=
  sq d (addV (grad X m d y w) (scale a w)) = 0

/-!
*Theorem 14.1.* A certified parameter $`w` satisfies, for every $`u`,

$$`J_y(u)=J_y(w)+Q(X(u-w))+\lambda D(u,w).`

For $`\lambda\ge0` it minimizes $`J_y`. For $`\lambda>0` every other minimizer agrees with it on the measured coordinates.

*Proof.* Pair the stationary vector with $`u-w` to obtain

$$`\langle G(w),u-w\rangle+ \lambda\langle w,u-w\rangle=0 .`

Expand the loss by Proposition 12.2. Write $`u=w+(u-w)` and expand its squared size. After multiplication of this second expansion by $`\lambda`, the two linear terms cancel by stationarity. For a nonnegative penalty the remaining terms in the excess are nonnegative. If another parameter does at least as well and $`\lambda>0`, its squared distance must vanish, which gives the coordinate claim by Lemma 9.2.

*Lean.* ridgePair, parameterGap, ridgeGap, ridgeMin, ridgeUnique.
-/

theorem ridgePair (h : certified X m d y w a) :
    dot d (grad X m d y w) u + a * dot d w u = 0 := by
  have hp := nullDot d _ u h
  rw [dotAdd, dotScale] at hp
  exact hp

theorem parameterGap :
    sq d u = sq d w + 2*dot d w (subV u w) +
      dist d u w := by
  have he : addV w (subV u w) = u := by
    funext i
    unfold addV subV
    grind
  have hh := sqAdd d w (subV u w)
  rw [he] at hh
  exact hh

theorem ridgeGap (h : certified X m d y w a) :
    ridge X m d y u a = ridge X m d y w a +
    sq m (evalX X d (subV u w)) + a*dist d u w := by
  have hp := ridgePair d y a (subV u w) m X w h
  unfold ridge
  rw [lossGap d y u m X w, parameterGap d u w]
  have ht := congrArg (fun v => 2*v) hp
  grind

theorem ridgeMin (ha : 0 ≤ a)
    (h : certified X m d y w a) :
    ridge X m d y w a ≤ ridge X m d y u a := by
  rw [ridgeGap d y a u m X w h]
  have hn := sqPos m (evalX X d (subV u w))
  have hp := Rat.mul_nonneg ha (sqPos d (subV u w))
  unfold dist
  grind

theorem ridgeUnique (ha : 0 < a)
    (h : certified X m d y w a)
    (hu : ridge X m d y u a ≤ ridge X m d y w a) :
    ∀ i, i < d → u i = w i := by
  rw [ridgeGap d y a u m X w h] at hu
  have hn := sqPos m (evalX X d (subV u w))
  have hp : 0 ≤ dist d u w := sqPos _ _
  have hz : dist d u w = 0 := by
    by_cases ht : 0 < dist d u w
    · have := Rat.mul_pos ha ht
      grind
    · grind
  intro i hi
  have hh := sqPrefix d (subV u w) hz i hi
  unfold subV at hh
  grind

/-!
## The source of a perturbation

Imagine auditing two versions of a training set after the labels were corrected. At this stage one might try to control the change of parameters by estimating each solution separately. Instead, we will compare their certificates against exactly the same direction. This is useful when most of the labels are unchanged or when the new labels involve only small corrections.

Let $`w` be certified at response $`y`, and $`u` at response $`z`, for the same $`\lambda`. Use the abbreviations $`v=u-w`, $`p=Xv` and $`e=z-y`. The vector $`p` is the change in the fitted values. We separate the geometry of the response change from the magnitude of the penalty.

*Lemma 14.2.* For any such two certificates,

$$`Q(p)+\lambda Q(v)=\langle e,p\rangle .`

*Proof.* Test both stationarity equations on $`v` and subtract the equation at $`w` from the equation at $`u`. For the data terms move the design from the backward residual to the direction using Lemma 12.1. The difference of the two residuals is $`p-e`, so the data contribution is $`\langle p-e,p\rangle`. The parameter contribution is $`\lambda\langle v,v\rangle`. Their sum is zero, yielding the assertion.

*Lean.* residualChange, testedRidge, responseIdentity.
-/

theorem residualChange :
    subV (resid X d z u) (resid X d y w) =
    subV (evalX X d (subV u w)) (subV z y) := by
  rw [evalSub]
  funext i
  unfold resid subV
  grind

theorem testedRidge (h : certified X m d y w a) :
    dot m (resid X d y w) (evalX X d x) +
    a * dot d w x = 0 := by
  rw [pairing]
  exact ridgePair d y a x m X w h

theorem responseIdentity
    (hw : certified X m d y w a)
    (hu : certified X m d z u a) :
    let p := evalX X d (subV u w)
    sq m p + a*dist d u w = dot m (subV z y) p := by
  let v := subV u w
  let p := evalX X d v
  have h1 := testedRidge d v y a m X w hw
  have h2 := testedRidge d v z a m X u hu
  have he := congrArg (fun r => dot m r p)
    (residualChange d y z u X w)
  change dot m (subV _ _) p = dot m (subV _ _) p at he
  rw [dotSub, dotSub] at he
  change dot m p p + a*dot d (subV u w) v =
    dot m (subV z y) p
  rw [dotSub]
  grind

/-!
*Theorem 14.3.* The response discrepancy has two exact decompositions,

$$`\begin{aligned} Q(e)&=Q(e-p)+Q(p)+2\lambda Q(v),\\ Q(e)&=Q(e-2p)+4\lambda Q(v). \end{aligned}`

In particular for $`\lambda\ge0` the fitted values are nonexpansive in squared distance. The parameter sensitivity admits the bound $`4\lambda D(u,w)\le Q(e)`.

*Proof.* Expand $`Q(e-p)` and replace $`\langle e,p\rangle` by Lemma 14.2. The two negative copies of $`Q(p)` combine with one positive copy. In $`Q(e-2p)` the four negative copies cancel all four positive copies. Rearrangement gives the equalities. Dropping nonnegative squares and, for the prediction bound, the nonnegative penalty contribution proves the inequalities.

*Lean.* responseSplit, responseTwice, fitStable, parameterStable.
-/

theorem responseSplit
    (hw : certified X m d y w a)
    (hu : certified X m d z u a) :
    let p := evalX X d (subV u w)
    dist m z y = sq m (subV (subV z y) p) +
      sq m p + 2*a*dist d u w := by
  have hh := responseIdentity d y z a u m X w hw hu
  dsimp only
  rw [sqSub]
  unfold dist at *
  grind

theorem responseTwice
    (hw : certified X m d y w a)
    (hu : certified X m d z u a) :
    let p := evalX X d (subV u w)
    dist m z y = sq m (subV (subV z y) (scale 2 p)) +
      4*a*dist d u w := by
  have hh := responseIdentity d y z a u m X w hw hu
  dsimp only
  rw [sqSub, sqScale, dotSwap, dotScale, dotSwap]
  unfold dist at *
  grind

theorem fitStable (ha : 0 ≤ a)
    (hw : certified X m d y w a)
    (hu : certified X m d z u a) :
    dist m (evalX X d u) (evalX X d w) ≤ dist m z y := by
  let p := evalX X d (subV u w)
  have hs := responseSplit d y z a u m X w hw hu
  have hn := sqPos m (subV (subV z y) p)
  have hp := Rat.mul_nonneg ha (sqPos d (subV u w))
  change sq m (subV _ _) ≤ _
  rw [← evalSub]
  unfold dist at *
  grind

theorem parameterStable
    (hw : certified X m d y w a)
    (hu : certified X m d z u a) :
    4*a*dist d u w ≤ dist m z y := by
  let p := evalX X d (subV u w)
  have hs := responseTwice d y z a u m X w hw hu
  have hn := sqPos m (subV (subV z y) (scale 2 p))
  grind

/-!
## Exercises

*Exercise 14.1.* At a new feature vector $`x`, bound the squared change of the predicted response. Use the same two certificates and a positive penalty. State the bound without a division and identify the quantity which becomes problematic if the test feature is unrestricted.

*Hint.* Use the second decomposition before applying the test feature size estimate.

*Solution 14.1.* Put $`q=\langle u,x\rangle-\langle w,x\rangle`. Exercise 9.1 gives $`q^2\le D(u,w)Q(x)`. Multiply by $`4\lambda\ge0` and apply the parameter sensitivity bound multiplied by $`Q(x)\ge0`. Thus $`4\lambda q^2\le Q(e)Q(x)`. The right side still depends on the squared size of the new feature. A uniform guarantee over test features by this argument would require control of that size.

*Lean.* testStable.
-/

theorem testStable (ha : 0 ≤ a)
    (hw : certified X m d y w a)
    (hu : certified X m d z u a) :
    let q := dot d u x - dot d w x
    4*a*(q*q) ≤ dist m z y * sq d x := by
  have hs := Rat.mul_le_mul_of_nonneg_right
    (parameterStable d y z a u m X w hw hu) (sqPos d x)
  have hp := Rat.mul_le_mul_of_nonneg_left
    (predictionChange d u w x) (show 0 ≤ 4*a by grind)
  grind

/-!
*Exercise 14.2.* Keep the response fixed. Two positive penalty values $`\lambda<\mu` give certified answers $`w` and $`u` respectively. Compare their squared parameter sizes and their unpenalized training losses. Allow equality in the conclusions even though the penalty values differ.

*Hint.* Each answer competes with the other under its own objective. Use both comparisons before eliminating either of the losses.

*Solution 14.2.* Add $`J_\lambda(w)\le J_\lambda(u)` and $`J_\mu(u)\le J_\mu(w)`, now using subscripts for penalties. The losses cancel and leave

$$`(\mu-\lambda)Q(u)\le(\mu-\lambda)Q(w).`

Positive cancellation gives $`Q(u)\le Q(w)`. The first comparison bounds $`F(w)-F(u)` by $`\lambda(Q(u)-Q(w))`, which is nonpositive. Hence the stronger penalty cannot improve unpenalized training loss at these certified fits. Neither conclusion orders the losses on a different design.

*Lean.* penaltyPath.
-/

theorem penaltyPath (ha : 0 ≤ a) (hab : a < b)
    (hw : certified X m d y w a)
    (hu : certified X m d y u b) :
    sq d u ≤ sq d w ∧ loss X m d y w ≤ loss X m d y u := by
  have h1 := ridgeMin d y a u m X w ha hw
  have h2 := ridgeMin d y b w m X u (by grind) hu
  unfold ridge at h1 h2
  have hs : sq d u ≤ sq d w := by
    apply Rat.le_of_mul_le_mul_left _
      (show 0 < b-a by grind)
    grind
  have hh := Rat.mul_le_mul_of_nonneg_left hs ha
  exact ⟨hs, by grind⟩

/-!
*Exercise 14.3.* Could the coefficient four on the left of the parameter stability bound be increased uniformly? Give two rational certificates on the one-entry design from Chapter 13 with penalty one. The parameter distance should be nonzero. Use them to test an arbitrary proposed replacement coefficient $`C`.

*Hint.* Equality in the second decomposition asks for $`e=2p` on the observation prefix. Choose the parameter change first, then recover the responses.

*Solution 14.3.* Take zero response and zero parameter for the first certificate. For the second take response two and parameter one. The single measured entry of the backward residual is zero in the first case and negative one in the second. Adding the respective parameters gives zero both times. The squared parameter distance is one, while the squared response distance is four. Any inequality of the required form at this pair therefore forces $`C\le4`. This witness concerns the bound across all designs and penalties. It does not rule out improvements after imposing further restrictions on the design or on the response changes.

*Lean.* sharpCertificates, sharpCoefficient.
-/

theorem sharpCertificates :
    certified scalarMat 1 1 zeroV zeroV 1 ∧
    certified scalarMat 1 1 (scale 2 ones) ones 1 := by
  simp only [certified, sq, dot, grad, back, resid,
    addV, subV, scale, evalX, scalarMat, ones, zeroV]
  grind

theorem sharpCoefficient
    (h : a * dist 1 ones zeroV ≤
      dist 1 (scale 2 ones) zeroV) : a ≤ 4 := by
  simp only [dist, sq, dot, subV, scale, ones, zeroV] at h
  grind

/-!
# 15. Kernel computation and ridge certificates

Suppose that the cost of constructing a parameter in the feature space is high, but a routine can return inner products of feature vectors. Can we train using these inner products and still provide a certificate for a feature-space predictor? We examine exactly the finite case in which the feature map is given by the rows of a rational matrix $`X`. The feature dimension $`d` and sample count $`m` can differ in either direction.

Define the Gram matrix $`K` by $`K_{ij}=\langle X_i,X_j\rangle`. An observation-space vector $`c` represents the parameter $`X^\top c`. This is a representation protocol. We will verify its predictions, a linear system for learning its coefficients, and a way to translate one iterative update. We will also give an explicit recovery statement for a certified ridge solution.

For a general study of representer theorems and penalties in function spaces see \[B-Rep\]. In this chapter no abstract kernel needs to be factored into features. The formal results start with feature vectors, even when the algorithmic side of an identity mentions only their pairings. Questions about constructing feature maps in infinite dimensions lie outside this setting.

## The two descriptions of a prediction
-/

def gram (X : Mat) (d : Nat) : Mat :=
  fun i j => dot d (X i) (X j)

/-!
*Proposition 15.1.* The matrix $`K` is symmetric. For every coefficient vector $`c`,

$$`X(X^\top c)=Kc,\qquad \langle c,Kc\rangle=Q(X^\top c)\ge0 .`

*Proof.* Symmetry is the symmetry of the row pairing. On row $`i` the first identity pairs $`X_i` with $`X^\top c`. Swap the slots and use Lemma 12.1 to move the backward map. The resulting pairing is that of $`c` with the vector of scores of $`X_i` on all rows. By symmetry of $`K` these scores are its row $`i`. Pair the identity once more with $`c` and apply the adjoint relation again. The result is the squared size of the represented parameter.

*Lean.* gramSwap, gramEval, gramSquare, gramPositive.
-/

theorem gramSwap (i j : Nat) :
    gram X d i j = gram X d j i := dotSwap _ _ _

theorem gramEval :
    evalX X d (back X m x) = evalX (gram X d) m x := by
  funext i
  change dot d (X i) (back X m x) = dot m (gram X d i) x
  have he : evalX X d (X i) = gram X d i := by
    funext j
    exact gramSwap d X j i
  rw [dotSwap, ← pairing, he, dotSwap]

theorem gramSquare :
    dot m x (evalX (gram X d) m x) = sq d (back X m x) := by
  rw [← gramEval, pairing]
  rfl

theorem gramPositive :
    0 ≤ dot m x (evalX (gram X d) m x) := by
  rw [gramSquare]
  exact sqPos _ _

/-!
## A system in observation coordinates

For $`\lambda` define a dual residual $`r_c=Kc-y+\lambda c`. We require only $`Q(r_c)=0` on the $`m` measured observations. This matters when padding has arbitrary values. Computing the residual uses the Gram matrix and responses, without assembling the represented vector.

*Lemma 15.2.* The backward map preserves sums, differences and scaling. A vector of zero measured squared size maps to the everywhere zero function.

*Proof.* In each output coordinate the backward map is a pairing against one column of $`X`. Use the first-slot identities of Lemma 9.1. For a vector with zero squared size apply Lemma 9.2 in that pairing, independently for every column, including padded columns.

*Lean.* backAdd, backSub, backScale, backZero.
-/

def dualResidual (X : Mat) (m d : Nat)
    (y x : Vec) (a : Rat) :=
  addV (resid (gram X d) m y x) (scale a x)

theorem backAdd :
    back X m (addV x y) =
    addV (back X m x) (back X m y) := by
  funext j
  exact dotAdd _ _ _ _

theorem backSub :
    back X m (subV x y) =
    subV (back X m x) (back X m y) := by
  funext j
  exact dotSub _ _ _ _

theorem backScale :
    back X m (scale a x) = scale a (back X m x) := by
  funext j
  exact dotScale _ _ _ _

theorem backZero (h : sq m x = 0) : back X m x = zeroV := by
  funext j
  exact nullDot _ _ _ h

/-!
*Theorem 15.3.* If $`Q(r_c)=0`, then $`X^\top c` has a ridge certificate at penalty $`\lambda`. In particular for $`\lambda\ge0` it minimizes the feature-space objective.

*Proof.* Apply the backward map to the dual residual. Lemma 15.2 and Proposition 15.1 identify the result as

$$`X^\top(X(X^\top c)-y)+\lambda X^\top c.`

The left side of this calculation is the backward image of a vector of zero squared size, hence is zero. The right side is precisely the stationary vector at the represented parameter. This proves certification. Invoke Theorem 14.1 for optimality when the penalty is nonnegative.

*Lean.* transferDual, dualFit, dualMinimum.
-/

theorem transferDual :
    back X m (dualResidual X m d y x a) =
    addV (grad X m d y (back X m x))
      (scale a (back X m x)) := by
  unfold dualResidual grad resid
  rw [gramEval, backAdd, backScale]

theorem dualFit
    (h : sq m (dualResidual X m d y x a) = 0) :
    certified X m d y (back X m x) a := by
  unfold certified
  rw [← transferDual, backZero _ _ _ h]
  exact dotZero d zeroV

theorem dualMinimum (ha : 0 ≤ a)
    (h : sq m (dualResidual X m d y x a) = 0) :
    ridge X m d y (back X m x) a ≤ ridge X m d y u a :=
  ridgeMin _ _ _ _ _ _ _ ha (dualFit _ _ _ _ _ _ h)

/-!
*Theorem 15.4.* Conversely, if $`w` is certified and $`\lambda\ne0`, its measured coordinates agree with those represented by

$$`c=-\lambda^{-1}(Xw-y).`

*Proof.* At each measured coordinate $`j` the certificate reads $`G(w)_j+\lambda w_j=0`. Applying $`X^\top` to $`c` gives $`-\lambda^{-1}G(w)` by linearity. Substitute the coordinate equation and use $`\lambda^{-1}\lambda=1`. This constructs a representing vector directly from the residual. The argument needs nonzero penalty even though the forward certificate implication did not.

*Lean.* represent.
-/

theorem represent (ha : a ≠ 0)
    (h : certified X m d y w a)
    (i : Nat) (hi : i < d) :
    back X m (scale (-(1/a)) (resid X d y w)) i =
      w i := by
  have hh := sqPrefix d _ h i hi
  change grad X m d y w i + a*w i = 0 at hh
  have he : 1/a*a = 1 := Rat.div_mul_cancel ha
  rw [backScale]
  change -(1/a)*grad X m d y w i = _
  have h1 := congrArg (fun q => (1/a)*q) hh
  have h2 := congrArg (fun q => q*w i) he
  grind

/-!
*Figure 15. Two routes to a prediction.*

The two branches record which variables a calculation retains. The certificate in this chapter specifies when training in observation coordinates is sufficient.

## Exercises

*Exercise 15.1.* A training routine maintains $`c` directly. Derive a coefficient update for one step of unregularized gradient descent from a represented state. Require equality of the returned parameters, including every padded coordinate. Explain which operations actually use the feature representation.

*Hint.* The data residual can be computed before the backward map is applied. Move that map outside the whole update.

*Solution 15.1.* Use $`c'=c-t(Kc-y)`. The new parameter is

$$`X^\top c'=X^\top c-tX^\top(Kc-y).`

Replace $`Kc` with $`X(X^\top c)` to recognize the gradient step at $`X^\top c`. This is an equality of functions by the coordinate identities of Lemma 15.2. The coefficient update uses only a Gram product and vector arithmetic. The backward map is needed if the actual feature-space parameter is requested. The equality gives a way to check an implementation maintaining both descriptions during a test run.

*Lean.* kernelStep.
-/

def dualStep (X : Mat) (m d : Nat) (y x : Vec) (t : Rat) :=
  subV x (scale t (resid (gram X d) m y x))

theorem kernelStep :
    back X m (dualStep X m d y x t) =
    step X m d y (back X m x) t := by
  unfold dualStep step grad resid
  rw [backSub, backScale, gramEval]

/-!
*Exercise 15.2.* For positive $`\lambda`, prove that the shifted Gram map has trivial measured kernel. More precisely, if $`Kc+\lambda c` has zero squared size on the observation prefix, prove that $`c` vanishes there. Then use this result to compare two computably different coefficient vectors with zero dual residual on the same observed data.

*Hint.* Pair the shifted image with $`c` and retain both terms, even if the Gram matrix itself has a null direction.

*Solution 15.2.* The pairing vanishes, and by Proposition 15.1 it equals $`Q(X^\top c)+\lambda Q(c)`. The first term is nonnegative and a positive $`Q(c)` would make the sum positive. Thus $`Q(c)=0`. For two coefficient vectors subtract the two dual residuals coordinatewise. Responses cancel and the forward difference rule gives the shifted image of their difference. This image vanishes on the prefix, so the difference has squared size zero. Lemma 9.2 gives agreement on the measured coefficients. The argument establishes uniqueness among supplied solutions without presupposing an inversion routine.

*Lean.* shiftedNull, dualUnique.
-/

theorem shiftedNull (ha : 0 < a)
    (h : sq m (addV (evalX (gram X d) m x)
      (scale a x)) = 0) : sq m x = 0 := by
  have hp := nullDot m _ x h
  rw [dotAdd, dotScale, dotSwap] at hp
  have hg := gramPositive d x m X
  change dot m x _ + a*sq m x = 0 at hp
  have hn := sqPos m x
  by_cases hs : 0 < sq m x
  · have := Rat.mul_pos ha hs
    grind
  · grind

theorem dualUnique (ha : 0 < a)
    (hx : sq m (dualResidual X m d y x a) = 0)
    (hz : sq m (dualResidual X m d y z a) = 0) :
    ∀ i, i < m → x i = z i := by
  have hs : sq m (subV x z) = 0 := by
    apply shiftedNull d (subV x z) a m X ha
    rw [evalSub]
    apply (sqVanish _ _).mpr
    intro i hi
    have h1 := sqPrefix _ _ hx i hi
    have h2 := sqPrefix _ _ hz i hi
    unfold dualResidual resid addV subV scale at h1 h2
    unfold addV subV scale
    grind
  intro i hi
  have hh := sqPrefix _ _ hs i hi
  unfold subV at hh
  grind

/-!
*Exercise 15.3.* Consider now the unshifted Gram map. Characterize exactly the coefficient perturbations $`c` invisible on the training predictions. Can such a perturbation change a prediction at an arbitrary new feature vector? Formulate invisibility using only the measured coordinates in each space.

*Hint.* Start with $`Q(Kc)=0` and test the training predictions against the coefficients themselves. For the reverse implication consider one row at a time.

*Solution 15.3.* If $`Q(Kc)=0` then $`\langle Kc,c\rangle=0`. Symmetry of the pairing and Proposition 15.1 identify this number with $`Q(X^\top c)`. Conversely, when $`Q(X^\top c)=0`, its pairing with every row is zero. Hence $`X(X^\top c)=Kc` has zero squared size on the training prefix. These two tests are equivalent even if a coefficient perturbation has large size in observation space. The same pairing argument applies at any test vector $`v`, so $`\langle X^\top c,v\rangle=0`. By linearity of the backward map, adding this perturbation to any coefficients leaves every represented prediction unchanged.

*Lean.* kernelNull, sameQuery.
-/

theorem kernelNull :
    sq m (evalX (gram X d) m x) = 0 ↔
    sq d (back X m x) = 0 := by
  constructor
  · intro h
    rw [← gramSquare, dotSwap]
    exact nullDot _ _ _ h
  · intro h
    rw [← gramEval]
    apply (sqVanish _ _).mpr
    intro i _
    change dot d (X i) (back X m x) = _
    rw [dotSwap, nullDot _ _ _ h]

theorem sameQuery
    (h : sq m (evalX (gram X d) m x) = 0) :
    dot d (back X m (addV z x)) u =
    dot d (back X m z) u := by
  have hs := (kernelNull d x m X).mp h
  rw [backAdd, dotAdd, nullDot _ _ _ hs]
  grind

/-!
# 16. What initialization selects

Unregularized least squares leaves open a question of selection. Two optimal parameters can agree on the observations yet behave differently as vectors. Does a particular optimization procedure distinguish them? We study ordinary, unpreconditioned gradient descent, starting at $`z` and using the same step $`t` throughout. We will ask first for an invariant of every finite trajectory. Only afterward will we impose an optimality condition on its terminal state.

There are three distinct issues in this problem. The choice of direction determines which coordinates of the trajectory are conserved. The quality of the step determines whether loss is controlled along the run. Finally, the relationship between a small loss gap and a small parameter error depends on the geometry of the design. Keeping the hypotheses separate is especially important when interpreting statements about implicit bias. For comparisons among optimization geometries and the role of convergence assumptions see \[B-IB\].

In this chapter a null direction is a vector $`v` satisfying $`Q(Xv)=0`. This definition only inspects measured rows. Write $`P(h)` for the property that $`\langle h,v\rangle=0` for every such $`v`. A claim of minimum distance is always relative to the measured parameter coordinates. We make no assumption that the design is injective.

## A conserved measurement
-/

def perpendicular (X : Mat) (m d : Nat) (x : Vec) :=
  ∀ v, sq m (evalX X d v) = 0 → dot d x v = 0

/-!
*Theorem 16.1.* At every step count $`k` and every rational step $`t` the iterate $`w_k` satisfies $`P(w_k-z)`. In particular $`\langle w_k,v\rangle=\langle z,v\rangle` on every null direction.

*Proof.* Any backward image is perpendicular to the null directions by the pairing identity, as seen in Exercise 12.3. In particular the gradient has this property regardless of the residual used to form it. For a null direction $`v`, pair the update with $`v`. The change is $`-t\langle G(w),v\rangle=0`. Induct from the initial pairing, then subtract the initial state inside the pairing. No bound on the magnitude of the update was needed.

*Lean.* perpendicularBack, conserved, trajectory.
-/

theorem perpendicularBack :
    perpendicular X m d (back X m x) := by
  intro v hv
  exact backNull d x v m X hv

theorem conserved (k : Nat)
    (h : sq m (evalX X d u) = 0) :
    dot d (iter X m d y z t k) u = dot d z u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter, step, dotSub, dotScale, ih]
    unfold grad
    rw [backNull _ _ _ _ _ h]
    grind

theorem trajectory (k : Nat) :
    perpendicular X m d (subV (iter X m d y z t k) z) := by
  intro v hv
  rw [dotSub, conserved d y z v m X t k hv]
  grind

/-!
## A finite selection theorem

*Lemma 16.2.* If $`P(w-z)` and $`Q(X(u-w))=0`, then

$$`D(u,z)=D(w,z)+D(u,w).`

*Proof.* Split $`u-z` into $`(w-z)+(u-w)`. The first term is perpendicular to every null direction, while the second is one by hypothesis. In the expansion of the squared size the cross term vanishes. The other two terms are the indicated distances.

*Lean.* splitDistance.
-/

theorem splitDistance
    (hw : perpendicular X m d (subV w z))
    (h : sq m (evalX X d (subV u w)) = 0) :
    dist d u z = dist d w z + dist d u w := by
  have he : subV u z = addV (subV w z) (subV u w) := by
    funext i
    unfold subV addV
    grind
  unfold dist
  rw [he, sqAdd, hw _ h]
  grind

/-!
*Theorem 16.3.* Suppose the iterate $`w_k` satisfies the normal equations. For every other parameter $`u` satisfying them,

$$`D(u,z)=D(w_k,z)+D(u,w_k).`

Thus among minimizers $`w_k` has least squared distance to the initialization. At initialization zero its squared size is minimal, with exact excess $`Q(u)-Q(w_k)=D(u,w_k)`.

*Proof.* Two stationary points have equal fitted values on the measured rows by Exercise 12.1. In the squared-distance statement use the difference rule for the forward map. This makes $`u-w_k` a null direction. Theorem 16.1 supplies the other hypothesis of Lemma 16.2. Apply that lemma and use nonnegativity of the extra squared distance. For zero initialization, subtracting the zero vector leaves each coordinate unchanged. Theorem 12.3 equates stationarity with optimality for the stated comparison class.

*Lean.* selected, nearest, fromZero, leastSize.
-/

theorem selected (k : Nat)
    (hk : sq d (grad X m d y (iter X m d y z t k)) = 0)
    (hu : sq d (grad X m d y u) = 0) :
    let v := iter X m d y z t k
    dist d u z = dist d v z + dist d u v := by
  apply splitDistance d z u m X _ (trajectory d y z m X t k)
  rw [evalSub]
  exact sameFit _ _ _ _ _ _ hu hk

theorem nearest (k : Nat)
    (hk : sq d (grad X m d y (iter X m d y z t k)) = 0)
    (hu : sq d (grad X m d y u) = 0) :
    dist d (iter X m d y z t k) z ≤ dist d u z := by
  have he := selected d y z u m X t k hk hu
  have hn : 0 ≤ dist d u (iter X m d y z t k) := sqPos _ _
  grind

theorem fromZero : dist d u zeroV = sq d u := by
  have he : subV u zeroV = u := by
    funext i
    unfold subV zeroV
    grind
  unfold dist
  rw [he]

theorem leastSize (k : Nat)
    (hk : sq d (grad X m d y (iter X m d y zeroV t k)) = 0)
    (hu : sq d (grad X m d y u) = 0) :
    let v := iter X m d y zeroV t k
    sq d u - sq d v = dist d u v := by
  have he := selected d y zeroV u m X t k hk hu
  dsimp only at he
  rw [fromZero, fromZero] at he
  grind

/-!
This result is conditional on a finite certificate. It does not assert that such a stopping time exists. The next result works before stationarity. Suppose we have a target minimizer $`u` whose displacement from the start already satisfies $`P(u-z)`. We require a lower estimate on precisely the set of vectors with this property,

$$`\mu Q(h)\le Q(Xh)\quad \text{whenever } P(h).`

This is an assumption on the design supplied by the analyst. We have no eigenvalue routine generating a positive value of $`\mu`.

*Theorem 16.4.* Let the assumptions on $`u` and the lower estimate above hold, and take an admissible nonnegative step. At every $`k`,

$$`kt\mu D(w_k,u)\le D(z,u).`

*Proof.* For any null direction pair it with $`w_k-u`. The two pairings both equal that with $`z`, one by conservation and the other by $`P(u-z)`. Hence $`P(w_k-u)`, and the lower estimate applies to precisely the current parameter error. Multiply it by $`kt\ge0`. Its right side is $`kt` times the squared distance of the fitted values by the forward difference rule. Exercise 13.2 bounds this by $`D(z,u)`. This comparison uses optimality only for the target.

*Lean.* trajectoryError, restrictedRate.
-/

theorem trajectoryError (k : Nat)
    (hu : perpendicular X m d (subV u z)) :
    perpendicular X m d (subV (iter X m d y z t k) u) := by
  intro v hv
  have hh := hu v hv
  rw [dotSub] at hh
  rw [dotSub, conserved d y z v m X t k hv]
  grind

theorem restrictedRate (k : Nat) (ht : 0 ≤ t)
    (h : admissible X m d t)
    (hu : sq d (grad X m d y u) = 0)
    (hp : perpendicular X m d (subV u z))
    (hl : ∀ v, perpendicular X m d v →
      a*sq d v ≤ sq m (evalX X d v)) :
    (k : Rat)*t*a*dist d (iter X m d y z t k) u ≤
    dist d z u := by
  have h1 := hl _ (trajectoryError d y z u m X t k hp)
  rw [evalSub] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left h1
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) ht)
  have h3 := fitRate d y z u m X t k ht h hu
  unfold dist at *
  grind

/-!
## Exercises

*Exercise 16.1.* A run reports exact interpolation. Show that this implies the stopping hypothesis in Theorem 16.3 even if its measured gradient has never been computed. Derive the same nearest-point identity against every other exact interpolator.

*Hint.* The forward residual is the vector whose squared size is tested. The backward map has a useful property for such a vector, including on padded coordinates.

*Solution 16.1.* If $`F(w)=0`, the residual has zero measured squared size. Lemma 15.2 therefore makes its backward image identically zero. The latter is $`G(w)`, so the normal equations hold. Apply the same reasoning to the other interpolator and substitute both results into Theorem 16.3. This particular certificate for stopping requires zero training loss, whereas the selection theorem itself permits a positive minimal loss.

*Lean.* exactNormal, closestExact.
-/

theorem exactNormal (h : loss X m d y w = 0) :
    sq d (grad X m d y w) = 0 := by
  unfold grad
  rw [backZero _ _ _ h]
  exact dotZero _ _

theorem closestExact (k : Nat)
    (hk : loss X m d y (iter X m d y z t k) = 0)
    (hu : loss X m d y u = 0) :
    let v := iter X m d y z t k
    dist d u z = dist d v z + dist d u v :=
  selected _ _ _ _ _ _ _ _ (exactNormal _ _ _ _ _ hk)
    (exactNormal _ _ _ _ _ hu)

/-!
*Exercise 16.2.* Compare two runs on the same design and responses with initializations $`z` and $`u`. Give a lower bound on the squared distance between their current parameters using only a fixed null direction $`v` and the initializations. The runs may have different step sizes and different iteration counts.

*Hint.* Choose the same measurement for both trajectories. Take the difference before applying any upper bound.

*Solution 16.2.* Write $`w` and $`w'` for the two current iterates. By Theorem 16.1,

$$`\langle w,v\rangle-\langle w',v\rangle =\langle z,v\rangle-\langle u,v\rangle .`

The square of the right side is therefore at most $`D(w,w')Q(v)` by Exercise 9.1. This cannot force a positive separation if the initial pairings agree. It is independent of the loss values and needs no step size restriction. In particular a claim about a small loss gap cannot bypass the initial discrepancy in a measured null direction.

*Lean.* separatedRuns.
-/

theorem separatedRuns (j k : Nat)
    (h : sq m (evalX X d x) = 0) :
    let p := dot d z x - dot d u x
    p*p ≤ dist d (iter X m d y z a j)
      (iter X m d y u b k) * sq d x := by
  have hh := predictionChange d (iter X m d y z a j)
    (iter X m d y u b k) x
  rw [conserved d y z x m X a j h,
    conserved d y u x m X b k h] at hh
  exact hh

/-!
*Exercise 16.3.* Test the role of the initial state with two measured coordinates and one observation. Take the design row $`(1,0)`, an arbitrary response $`y_0` and a unit step. Find the parameter after one update from an arbitrary $`z`. Show directly that this is an interpolator and that its squared size can exceed the one reached from the zero initialization. Quantify the discrepancy without referring to a limiting process.

*Hint.* The two entries of the backward residual come from different columns. Compute both before comparing the solutions.

*Solution 16.3.* The initial fitted value is $`z_0`. The backward residual has coordinates $`(z_0-y_0,0)`, so one update gives $`(y_0,z_1)`. Its prediction equals the response. Starting at zero instead gives $`(y_0,0)`, again interpolating. Subtraction of the two squared sizes leaves exactly $`z_1^2`. For an initial second coordinate equal to one the excess equals one. Thus even at identical training loss the initialization can determine the size of the selected parameter.

This calculation also supplies a direct way to read the abstract selection statement. The update uses only the visible coordinate for fitting the response, while the second coordinate retains precisely the value preferred by the initialization. Both conclusions here are for a finite computation with a fixed design and can be checked without a tolerance for stationarity.

*Lean.* firstStep, firstFit, initializationCost, unitExcess.
-/

def firstRow : Mat := fun _ j => if j = 0 then 1 else 0

def firstRun (y z : Vec) := iter firstRow 1 2 y z 1 1

theorem firstStep :
    firstRun y z 0 = y 0 ∧ firstRun y z 1 = z 1 := by
  simp [firstRun, iter, step, subV, scale, grad,
    back, resid, evalX, dot, firstRow]
  grind

theorem firstFit :
    loss firstRow 1 2 y (firstRun y z) = 0 := by
  have h := firstStep y z
  simp [loss, sq, dot, resid, subV, evalX, firstRow]
  grind

theorem initializationCost :
    sq 2 (firstRun y z) - sq 2 (firstRun y zeroV) =
      z 1*z 1 := by
  have h := firstStep y z
  have hh := firstStep y zeroV
  simp only [sq, dot, h.1, h.2, hh.1, hh.2, zeroV]
  grind

theorem unitExcess :
    sq 2 (firstRun y ones) - sq 2 (firstRun y zeroV) =
      1 := by
  rw [initializationCost]
  unfold ones
  grind

end X13.Dynamics

/-!
# 17. What arrives at a vertex?
-/

namespace X13.Graph

/-!
An atom in a molecular graph receives information from its neighbors. Its input record might list carbon before oxygen in one file and oxygen before carbon in another. Should a model change its prediction because a file was sorted? Should it change its prediction when another carbon is added? These are separate design decisions. The distinction between order and multiplicity will determine which information can reach a later layer.

Gilmer and collaborators \[C-MP\] organize a graph prediction model around exchanging messages and reading out a graph representation. We start with a question internal to one exchange. What is the input type of a layer that may use the multiplicity of a message but has no access to its position? We will allow arbitrary finite lists, including the empty list. No upper bound on degree or numerical representation of the features is imposed.

The representation viewpoint of Deep Sets \[C-DS\] is useful background. That paper studies numerical representations of functions invariant to permutations. Our first construction addresses a different level of description. We identify lists that differ only in their order. We ask which functions are well defined on the resulting objects before choosing a numerical encoding or a family of trainable parameters.

## Bags from lists

For a type $`A` of features, write $`[u]` for the bag represented by a finite list $`u` of elements of $`A`. Formally this is the quotient of lists by the permutation relation. A permutation can be obtained by keeping a common first element and permuting the tail, exchanging adjacent elements and composing such changes, with the empty permutation as the base case. We use the equivalence relation on lists in the standard library.

A function $`f` on lists is called symmetric if $`f(u)=f(v)` whenever $`u` and $`v` are permutations. The operation called lifting below accepts such a function together with the evidence of symmetry. Its output has bags as its domain.
-/

variable {A B C V W Z : Type}

def perms (A : Type) : Setoid (List A) where
  r := List.Perm
  iseqv := ⟨List.Perm.refl, List.Perm.symm,
    List.Perm.trans⟩

def Bag (A : Type) := Quotient (perms A)

def bag (s : List A) : Bag A :=
  Quotient.mk (perms A) s

def Symmetric (f : List A → B) : Prop :=
  ∀ u v, u.Perm v → f u = f v

def liftBag (f : List A → B) (h : Symmetric f) :
    Bag A → B := Quotient.lift f h

/-!
*Theorem 17.1.* Two lists represent the same bag exactly when they are permutations. A symmetric function on lists has a unique extension to bags that agrees with its value on every representing list. Conversely the composite of any function on bags with the map taking a list to its bag is symmetric.

*Proof.* The quotient identifies related representatives, and exactness of the quotient of an equivalence relation recovers the relation from equality. For existence use the given symmetry as the proof that evaluating on a representative respects the relation. Evaluation on the bag of a list then gives the original value by the defining rule of the quotient. For uniqueness, compare two proposed extensions at an arbitrary bag by choosing a representing list. Both give the original value on that list. In the reverse direction equality of the input bags implies equality after applying the function.

*Lean.* bagEq, liftValue, factorsBack, liftUnique.
-/

theorem bagEq {u v : List A} :
    bag u = bag v ↔ u.Perm v :=
  ⟨Quotient.exact, Quotient.sound (s := perms A)⟩

theorem liftValue (f : List A → B)
    (h : Symmetric f) (s : List A) :
    liftBag f h (bag s) = f s := rfl

theorem factorsBack (f : Bag A → B) :
    Symmetric (fun u => f (bag u)) := by
  intro u v h
  exact congrArg f (bagEq.mpr h)

theorem liftUnique (f : List A → B)
    (h : Symmetric f) (g : Bag A → B)
    (hg : ∀ s, g (bag s) = f s) :
    g = liftBag f h := by
  funext w
  refine Quotient.inductionOn w ?_
  intro s
  exact hg s

/-!
## Applying an encoder

Let $`f:A\to B` be an encoder for a single message. Define $`f_\#` on bags by applying the encoder to every occurrence. A noninjective encoder is allowed. Later a vertex will encode the features on the other ends of its incoming edges using the same rule at each occurrence.

*Proposition 17.2.* The operation $`f_\#` respects changes of representative, preserves bag size, sends the identity encoder to the identity on bags and respects composition. In particular a sequence of two encoders can be replaced by their pointwise composite before the messages are collected.

*Proof.* The map of a permutation by $`f` is a permutation of the mapped lists, making the lift legitimate. For size use invariance of list length under permutation and under mapping. Check the identity and composition on a representing list. In the composition case both procedures put $`g(f(a))` in place of each occurrence of $`a`. The list map laws and the quotient rule give the desired equalities.

*Lean.* encodeOk, encodeList, sizeList, sizeEncode, encodeId, encodeComp.
-/

theorem encodeOk (f : A → B) :
    Symmetric (fun u => bag (u.map f)) := by
  intro u v h
  exact bagEq.mpr (h.map f)

def encode (f : A → B) : Bag A → Bag B :=
  liftBag _ (encodeOk f)

def size : Bag A → Nat :=
  liftBag List.length (fun _ _ h => h.length_eq)

theorem encodeList (f : A → B) (u : List A) :
    encode f (bag u) = bag (u.map f) := rfl

theorem sizeList (u : List A) :
    size (bag u) = u.length := rfl

theorem sizeEncode (f : A → B) (w : Bag A) :
    size (encode f w) = size w := by
  refine Quotient.inductionOn w ?_
  intro s
  exact List.length_map (f := f) (as := s)

theorem encodeId (w : Bag A) :
    encode id w = w := by
  refine Quotient.inductionOn w ?_
  intro s
  change encode id (bag s) = bag s
  rw [encodeList, List.map_id]

theorem encodeComp (f : A → B) (g : B → C)
    (w : Bag A) :
    encode g (encode f w) = encode (g ∘ f) w := by
  refine Quotient.inductionOn w ?_
  intro s
  change encode g (encode f (bag s)) =
    encode (g ∘ f) (bag s)
  simp only [encodeList, List.map_map]

/-!
## Which values identify the bag?

For a feature alphabet with a decidable equality test, define the histogram at $`a` to be the number of occurrences of $`a`. We use the Boolean equality interface with the requirement that its test agrees with equality. The histogram is a function of the queried feature. We make no assumption that the entire alphabet can be listed in memory.

*Theorem 17.3.* Two bags on such an alphabet are equal exactly when all their histogram entries agree.

*Proof.* Counting a particular feature is unchanged by list permutation, so the histogram is a function on bags. Equal inputs give equal counts. Conversely, choose representatives of the two bags. The standard list characterization of permutation by the counts of all elements gives a permutation of the representatives. Theorem 17.1 then gives equality of the bags.

*Lean.* histList, histComplete.
-/

def hist [BEq A] (a : A) : Bag A → Nat :=
  liftBag (List.count a)
    (fun _ _ h => h.count_eq a)

theorem histList [BEq A] (a : A) (s : List A) :
    hist a (bag s) = s.count a := rfl

theorem histComplete [BEq A] [LawfulBEq A]
    (v w : Bag A) :
    v = w ↔ ∀ a, hist a v = hist a w := by
  constructor
  · intro h a
    rw [h]
  · refine Quotient.inductionOn₂ v w ?_
    intro u s h
    exact bagEq.mpr (List.perm_iff_count.mpr h)

/-!
*Figure 17. Order and multiplicity.*

The first two rows reorder a bag. The third changes one label. The histogram keeps multiplicities while omitting the order.

## Exercises

*Exercise 17.1.* A developer proposes to read the first natural number in the incoming list, returning zero for an empty input. Can a function of bags implement this rule on every list?

*Hint.* Try a list of length two, with distinct entries, and exchange the entries.

*Solution 17.1.* The lists $`(1,2)` and $`(2,1)` represent the same bag by a single exchange. The proposed rule gives one and two respectively. Applying any function of the bag to that equality forces these two outputs to coincide, a contradiction.

*Lean.* noFirst.
-/

theorem noFirst :
    ¬ ∃ f : Bag Nat → Nat,
      ∀ s : List Nat, f (bag s) = s.headD 0 := by
  rintro ⟨f,h⟩
  have e : bag [1,2] = bag [2,1] :=
    bagEq.mpr (List.Perm.swap 2 1 [])
  have t := congrArg f e
  rw [h, h] at t
  exact (by decide : (1 : Nat) ≠ 2) t

/-!
*Exercise 17.2.* Suppose an encoder $`f` admits a decoder $`g` with $`g(f(a))=a` for every input. Can two different bags become equal after applying the encoder separately at every occurrence?

*Hint.* Apply the decoder to both proposed outputs.

*Solution 17.2.* The pointwise equation identifies the composite encoder with the identity. By Proposition 17.2, decoding an encoded bag gives that same bag. Equality after encoding therefore implies equality before encoding, even with repeated messages.

*Lean.* encodeLeft, encodeInjective.
-/

theorem encodeLeft (f : A → B) (g : B → A)
    (h : ∀ a, g (f a) = a) (w : Bag A) :
    encode g (encode f w) = w := by
  have e : g ∘ f = id := funext h
  rw [encodeComp, e, encodeId]

theorem encodeInjective (f : A → B) (g : B → A)
    (h : ∀ a, g (f a) = a) (u v : Bag A)
    (e : encode f u = encode f v) : u = v := by
  calc
    u = encode g (encode f u) := (encodeLeft f g h u).symm
    _ = encode g (encode f v) := congrArg (encode g) e
    _ = v := encodeLeft f g h v


/-!
# 18. Changing names without changing predictions

A graph classifier may receive the same molecule under many numberings of its atoms. A vertex predictor faces a more precise requirement. Renumbering should carry each predicted value to the corresponding atom. This is equivariance. A scalar prediction for the whole molecule would instead be required to remain unchanged, a property called invariance. We separate the two requirements. This chapter studies predictions at a vertex. Chapter 20 returns to a scalar or more general readout.

## An architecture with variable feature types

Let $`G` give each vertex $`v` a finite list $`G(v)` of incoming neighbors. The vertex type is arbitrary. A finite graph may be encoded by a finite type of vertices, but none of the local operations requires an enumeration of that type. Loops, directed edges, multiple occurrences and empty neighbor lists are allowed. The convention is that $`u` in $`G(v)` sends information to $`v`. No edge labels or extra vertex identifiers are supplied to the layer.

Choose a type $`F_t` for the features at time $`t`. A network consists of a sequence of functions $`L_t` taking a current state and a bag of current states to a new state in $`F_{t+1}`. These functions are shared across vertices and may differ across times. We use an initial field $`x` assigning to every vertex a state of type $`F_0`. Define

$$`\begin{aligned} h_0(v)&=x(v),\\ h_{t+1}(v)&=L_t(h_t(v),[h_t(u):u\in G(v)]) . \end{aligned}`

The square brackets on the second line collect occurrences into a bag. This is a synchronous update. The entire right side uses the old field. Our layer can process the receiver state and the whole bag jointly. This choice abstracts the aggregation step in \[C-MP\] and makes no assumption about how many real parameters would be needed to implement the layer.
-/

abbrev Graph (V : Type) := V → List V

abbrev Net (F : Nat → Type) :=
  (t : Nat) → F t → Bag (F t) → F (t+1)

variable {F : Nat → Type}

def inbox (G : Graph V) (x : V → A) (v : V) : Bag A :=
  encode x (bag (G v))

def state (L : Net F) (G : Graph V) (x : V → F 0) :
    (t : Nat) → V → F t
  | 0 => x
  | t+1 => fun v => L t (state L G x t v)
      (inbox G (state L G x t) v)

/-!
## Local transport

For graphs $`G,H` on vertex types $`V,W` a map $`f:V\to W` respects the neighborhoods if for every $`v` the image list of $`G(v)` under $`f` is a permutation of $`H(f(v))`. We call this the local transport condition. It does not include global bijectivity. This formulation lets one check relabelings as well as comparisons between graphs of different sizes.

*Lemma 18.1.* If $`f` respects the neighborhoods and two fields satisfy $`x(v)=y(f(v))` everywhere, their incoming bags at $`v` and $`f(v)` are equal. Two consecutive maps respecting neighborhoods have a composite respecting neighborhoods.

*Proof.* Collect the original neighbor list into a bag. Encoding first by $`f` and then by $`y` is the same as encoding once by $`y\circ f`, which is $`x`. The first encoding produces the target neighborhood bag by hypothesis. For composition apply the same mapping law with the second vertex map in place of $`y`, then use its neighborhood condition.

*Lean.* transportBag, transportInbox, transportComp.
-/

def Transports (G : Graph V) (H : Graph W)
    (f : V → W) : Prop :=
  ∀ v, ((G v).map f).Perm (H (f v))

theorem transportBag {G : Graph V} {H : Graph W}
    {f : V → W} (e : Transports G H f) (v : V) :
    encode f (bag (G v)) = bag (H (f v)) :=
  bagEq.mpr (e v)

theorem transportInbox {G : Graph V} {H : Graph W}
    {f : V → W} (e : Transports G H f)
    {x : V → A} {y : W → A}
    (h : ∀ v, x v = y (f v)) (v : V) :
    inbox G x v = inbox H y (f v) := by
  have a : x = y ∘ f := funext h
  unfold inbox
  rw [a, ← encodeComp, transportBag e]

theorem transportComp {G : Graph V} {H : Graph W}
    {K : Graph Z} {f : V → W} {g : W → Z}
    (e : Transports G H f) (a : Transports H K g) :
    Transports G K (g ∘ f) := by
  intro v
  rw [← bagEq, ← encodeList, ← encodeComp,
    transportBag e, transportBag a]
  rfl

/-!
*Theorem 18.2.* Suppose $`f` respects neighborhoods and carries the initial features correctly. For every network and every depth, the state at $`v` on $`G` agrees with the state at $`f(v)` on $`H`.

*Proof.* Induct on depth with the statement simultaneous over vertices. At depth zero use the feature hypothesis. At the next depth, the first input of the two updates agrees by the induction hypothesis at the receiver. The second agrees by Lemma 18.1 applied to the entire previous fields. The common function at this layer therefore produces the same new state.

*Lean.* transportState.
-/

theorem transportState (L : Net F)
    {G : Graph V} {H : Graph W} {f : V → W}
    (e : Transports G H f)
    {x : V → F 0} {y : W → F 0}
    (h : ∀ v, x v = y (f v)) (t : Nat) :
    ∀ v, state L G x t v = state L H y t (f v) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro v
    simp only [state]
    rw [ih v, transportInbox e ih]

/-!
## Which changes could reach a receiver?

Define the receptive field recursively as a relation. At depth zero only the receiver is present. At depth $`t+1` include its previous field and the previous field of every sender. The first inclusion reflects access to the old receiver state. The definition records possible dependence, with no assertion that the layer actually uses a particular input.

*Theorem 18.3.* On a fixed graph, agreement of two initial feature assignments on the depth-$`t` receptive field of $`v` implies equality of their states at $`v` at depth $`t`.

*Proof.* Induct on depth, allowing the receiver to vary. At depth zero the hypothesis gives agreement at the receiver itself. At a successor step restrict agreement first to the previous field of the receiver. This gives equality of its old states. Then take any occurrence in its neighbor list. Its previous field lies in the new receptive field by the second clause of the definition. The induction hypothesis gives equality at that sender. The two lists of incoming states agree pointwise, hence give equal bags. Applying the layer finishes the proof.

*Lean.* inboxLocal, stateLocal.
-/

def reaches (G : Graph V) : Nat → V → V → Prop
  | 0, v, w => w = v
  | t+1, v, w => reaches G t v w ∨
      ∃ u, u ∈ G v ∧ reaches G t u w

theorem inboxLocal (G : Graph V) (x y : V → A)
    (v : V) (e : ∀ u, u ∈ G v → x u = y u) :
    inbox G x v = inbox G y v := by
  unfold inbox
  rw [encodeList, encodeList, List.map_congr_left e]

theorem stateLocal (L : Net F) (G : Graph V)
    (x y : V → F 0) (t : Nat) (v : V)
    (h : ∀ w, reaches G t v w → x w = y w) :
    state L G x t v = state L G y t v := by
  induction t generalizing v with
  | zero => exact h v rfl
  | succ t ih =>
    have a := ih v (fun w hw => h w (Or.inl hw))
    have b : ∀ u, u ∈ G v →
        state L G x t u = state L G y t u := by
      intro u hu
      exact ih u (fun w hw =>
        h w (Or.inr ⟨u, hu, hw⟩))
    simp only [state]
    rw [a, inboxLocal G _ _ v b]

/-!
*Figure 18. A receiver on a path.*

Use both orientations of each edge. The shorter arrows indicate immediate neighbors and the longer arrows indicate the reach of a second round. Compare this path with the recursive locality predicate.

## Exercises

*Exercise 18.1.* Suppose a map within one graph respects neighborhoods and leaves the initial features unchanged. If two vertices have the same image, prove that no layer of the model can give them different states.

*Hint.* Compare both states to the state at their common image.

*Solution 18.1.* Apply Theorem 18.2 with identical source and target graph and identical initial fields. The state at each vertex agrees with that at its image. Replace the first image by the second using the given equality, then use the second state equality backwards. The argument needs no inverse map.

*Lean.* sameImage.
-/

theorem sameImage (L : Net F) (G : Graph V)
    (f : V → V) (e : Transports G G f)
    (x : V → F 0) (h : ∀ v, x v = x (f v))
    (u v : V) (a : f u = f v) (t : Nat) :
    state L G x t u = state L G x t v := by
  have k := transportState L e h t
  exact (k u).trans
    ((congrArg (state L G x t) a).trans (k v).symm)

/-!
*Exercise 18.2.* A data loader reorders each neighbor list independently, with no change to the features or vertex set. Prove equality of the entire state fields at every depth.

*Hint.* Use the identity map on vertices.

*Solution 18.2.* Mapping each list by the identity leaves it unchanged. Thus the assumed permutation at each vertex is precisely the required local transport. The initial field agrees with itself under the identity. Apply Theorem 18.2 pointwise and use equality of functions from equality at every argument.

*Lean.* reorderState.
-/

theorem reorderState (L : Net F) (G H : Graph V)
    (e : ∀ v, (G v).Perm (H v)) (x : V → F 0)
    (t : Nat) :
    state L G x t = state L H x t := by
  have a : Transports G H id := by
    intro v
    rw [List.map_id]
    exact e v
  exact funext (transportState L a
    (x := x) (y := x) (fun _ => rfl) t)


/-!
*Exercise 18.3.* The graph and network are fixed, but two runs produce different states at one receiver after $`t` steps. Show that a feature must have changed at a vertex in its depth-$`t` receptive field. If all changes were confined to a single site, what can be deduced about that site?

*Hint.* Apply the contrapositive of the locality statement before trying to trace individual messages.

*Solution 18.3.* If no reachable initial value differed, every vertex in the field would have equal initial values, and Theorem 18.3 would give equal outputs. Choose a reachable vertex with unequal values. If all other vertices kept their features, this witness has to be the specified site. Replacing it by that site gives the desired reachability. This identifies a necessary location for a change without assuming the network is injective.

*Lean.* changedSource, singleSource.
-/

theorem changedSource (L : Net F) (G : Graph V)
    (x y : V → F 0) (t : Nat) (v : V)
    (e : state L G x t v ≠ state L G y t v) :
    ∃ w, reaches G t v w ∧ x w ≠ y w := by
  apply Classical.byContradiction
  intro h
  apply e
  apply stateLocal
  intro w hw
  apply Classical.byContradiction
  intro k
  exact h ⟨w,hw,k⟩

theorem singleSource (L : Net F) (G : Graph V)
    (x y : V → F 0) (t : Nat) (v u : V)
    (e : state L G x t v ≠ state L G y t v)
    (h : ∀ w, w ≠ u → x w = y w) :
    reaches G t v u := by
  obtain ⟨w,hw,d⟩ := changedSource L G x y t v e
  have a : w = u := by
    apply Classical.byContradiction
    intro b
    exact d (h w b)
  rw [← a]
  exact hw

/-!
# 19. The exact color refinement criterion

How much information can a vertex receive if the designer may choose any state type and any update functions? We can imagine an unusually expensive network. Instead of compressing the receiver state and the bag of messages into a short vector, it keeps both in their entirety. Its output is a nested record. Our question is whether even the most discriminating update in Chapter 18 can extract more information than this record.

The comparison is closely related to the use of color refinement in the expressivity literature \[C-WL\] \[C-Xu\]. In the one-dimensional Weisfeiler–Leman procedure a new color records an old color and a multiset of neighboring colors, up to a consistent naming of the new colors. We use the record itself as the name. This avoids a dictionary that might assign the same integer to unrelated signatures in separate runs. The definition also permits comparison between graphs on different vertex types.

## Typed signatures

Fix an initial label type $`A`. Define feature types recursively by

$$`C_0=A,\qquad C_{t+1}=C_t\times\operatorname{Bag}(C_t).`

The update takes the pair of its arguments. Call the resulting state the color of a vertex at depth $`t`. The update is allowed to change type at every step, as in Chapter 18. No equality test on $`A` is required to define the signatures. We work with mathematical equality, without claiming that it can always be decided by an algorithm.
-/

def Color (A : Type) : Nat → Type
  | 0 => A
  | t+1 => Color A t × Bag (Color A t)

def palette (A : Type) : Net (Color A) :=
  fun _ c s => (c,s)

def color (G : Graph V) (x : V → A)
    (t : Nat) : V → Color A t :=
  state (palette A) G x t

/-!
*Proposition 19.1.* Two vertices have equal colors after one additional round exactly when their preceding colors agree and their lists of preceding neighbor colors are permutations. In particular, once two colors differ, they remain different at every later depth.

*Proof.* Unfold the update. Equality of ordered pairs is equivalent to equality of both components. For the second component, mapping the field over the neighbor list and taking its bag gives precisely the incoming field of Chapter 18. Equality of those bags is permutation by Theorem 17.1. To prove persistence, suppose colors agree after a further $`d` rounds. Induct on $`d`, removing one common outer pair at each successor step. This forces equality at the starting depth. Take the contrapositive.

*Lean.* colorStep, equalNext, stripRounds, differencePersists.
-/

theorem colorStep (G : Graph V) (x : V → A)
    (t : Nat) (v : V) :
    color G x (t+1) v =
    (color G x t v, inbox G (color G x t) v) := rfl

theorem equalNext (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t : Nat) :
    color G x (t+1) v = color H y (t+1) w ↔
    color G x t v = color H y t w ∧
    ((G v).map (color G x t)).Perm
      ((H w).map (color H y t)) := by
  rw [colorStep, colorStep, ← bagEq]
  constructor
  · intro h
    exact Prod.mk.inj h
  · rintro ⟨a,b⟩
    exact congr (congrArg Prod.mk a) b

theorem stripRounds (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t d : Nat)
    (h : color G x (t+d) v = color H y (t+d) w) :
    color G x t v = color H y t w := by
  induction d with
  | zero => exact h
  | succ d ih =>
    exact ih ((equalNext G H x y v w (t+d)).mp h).1

theorem differencePersists (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t d : Nat)
    (h : color G x t v ≠ color H y t w) :
    color G x (t+d) v ≠ color H y (t+d) w :=
  fun e => h (stripRounds G H x y v w t d e)

/-!
## Compiling an arbitrary update into a decoder

Fix a network $`L` with types $`F_t` and an initial encoding $`e:A\to F_0`. The decoder at depth zero applies $`e`. For a record $`(c,B)` at depth $`t+1`, decode $`c`, decode each occurrence in $`B`, and call the layer $`L_t` on the two results. The network and the label encoder are the only inputs to the construction other than the record. There is no graph argument.
-/

def decode (L : Net F) (e : A → F 0) :
    (t : Nat) → Color A t → F t
  | 0 => e
  | t+1 => fun c => L t (decode L e t c.1)
      (encode (decode L e t) c.2)

/-!
*Theorem 19.2.* At every depth the field produced by the network on encoded labels equals the pointwise decoding of the color field.

*Proof.* At depth zero decoding a label performs the prescribed initial encoding. Suppose the claim holds simultaneously at all vertices at depth $`t`. For any receiver, applying the decoder to each incoming color gives exactly the incoming network bag. Indeed composition of two encoders on a bag is pointwise composition on each representative, by Proposition 17.2. The receiver's own decoded state is correct by the induction hypothesis. Applying $`L_t` is now the prescribed next network step. This proves equality at every vertex.

*Lean.* decodeInbox, factorState.
-/

theorem decodeInbox (G : Graph V) (x : V → A)
    (f : A → B) (v : V) :
    inbox G (f ∘ x) v = encode f (inbox G x v) :=
  (encodeComp x f (bag (G v))).symm

theorem factorState (L : Net F) (e : A → F 0)
    (G : Graph V) (x : V → A) (t : Nat) :
    state L G (e ∘ x) t = decode L e t ∘ color G x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    simp only [state, ih]
    rw [decodeInbox]
    rfl

/-!
The next comparison allows the designer to choose the entire network after being told which two inputs are to be compared. Both inputs must be evaluated by that same choice. The quantifier over architectures includes the expensive record-valued one. This last point is important when interpreting the converse.

*Theorem 19.3.* For any two labeled vertices at a given depth, their colors agree exactly when every network of Chapter 18 with every common initial encoding gives them equal states at that depth.

*Proof.* Equal colors supply equal arguments to the common decoder, so Theorem 19.2 proves one implication for an arbitrary network. For the other, choose the color types, the pair-forming update and the identity encoding of labels. The assumed agreement of all networks includes agreement for this choice, whose state is the color by definition.

*Lean.* colorCriterion.
-/

def indist (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t : Nat) : Prop :=
  ∀ (T : Nat → Type) (L : Net T) (e : A → T 0),
    state L G (e ∘ x) t v = state L H (e ∘ y) t w

theorem colorCriterion (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t : Nat) :
    color G x t v = color H y t w ↔
    indist G H x y v w t := by
  constructor
  · intro h T L e
    rw [factorState, factorState]
    exact congrArg (decode L e t) h
  · intro h
    exact h (Color A) (palette A) id

/-!
## Exercises

*Exercise 19.1.* If two vertices have different incoming degrees, show that their colors differ at every positive depth even when their initial labels agree.

*Hint.* Test the sizes of the incoming bags in the final pair.

*Solution 19.1.* Suppose colors at depth $`t+1` agree. Proposition 19.1 gives a permutation of lists obtained by mapping the preceding color field over the two neighbor lists. A permutation preserves length and a pointwise map preserves length. Therefore the two original lengths agree, contradicting the degree hypothesis. The argument does not even require equality of the initial labels.

*Lean.* degreeSeparates.
-/

theorem degreeSeparates (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t : Nat) (h : (G v).length ≠ (H w).length) :
    color G x (t+1) v ≠ color H y (t+1) w := by
  intro e
  have k := ((equalNext G H x y v w t).mp e).2
  have eq := k.length_eq
  simp only [List.length_map] at eq
  exact h eq

/-!
*Exercise 19.2.* A researcher coarsens the initial label alphabet by a map $`f:A\to B`. Can the change distinguish a pair whose original colors agreed at depth $`t`?

*Hint.* View the new refinement as one of the networks in the criterion for the original labels.

*Solution 19.2.* By Theorem 19.3 every common encoding and network agrees at the pair. Choose $`f` as the encoding and the record-valued network over $`B` as the network. Its states are the new colors. Thus the proposed distinction cannot occur. The theorem concerns equality at the given depth and places no injectivity assumption on the relabeling of features.

*Lean.* coarsenColor.
-/

theorem coarsenColor (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t : Nat) (f : A → B)
    (h : color G x t v = color H y t w) :
    color G (f ∘ x) t v = color H (f ∘ y) t w :=
  (colorCriterion G H x y v w t).mp h
    (Color B) (palette B) f


/-!
*Exercise 19.3.* Suppose an initial change of labels has a left inverse on the original alphabet. Prove that it preserves the equality test on colors in both directions at every depth, even for two different graphs.

*Hint.* Apply the preceding exercise twice, first to the change and then to the inverse.

*Solution 19.3.* Write $`f` for the initial change and $`g` for a left inverse. Forward preservation follows by coarsening with $`f`. If the changed colors agree, coarsen again with $`g`. At each vertex the resulting label is $`g(f(x))=x`. Both original label fields are therefore recovered in the second coarsening, so the original colors agree. This argument compares equality tests and does not require identifying colors belonging to different feature types.

*Lean.* reversibleColors.
-/

theorem reversibleColors (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A) (v : V) (w : W)
    (t : Nat) (f : A → B) (g : B → A)
    (h : ∀ z, g (f z) = z) :
    color G x t v = color H y t w ↔
    color G (f ∘ x) t v = color H (f ∘ y) t w := by
  constructor
  · exact coarsenColor G H x y v w t f
  · intro e
    have a := coarsenColor G H _ _ v w t g e
    have b : g ∘ (f ∘ x) = x :=
      funext (fun i => h (x i))
    have c : g ∘ (f ∘ y) = y :=
      funext (fun i => h (y i))
    rw [b,c] at a
    exact a

/-!
# 20. Readouts and collisions

Suppose we have a molecular classifier whose prediction must be a single score. It begins with an update at each vertex. What remains is to turn the collection of final states into a graph-level answer. A prediction task about a marked group of atoms may need a readout on just that group. A graph classification task usually calls for all vertices. We make the selection part of the input.

Let $`s` be a list of vertices to inspect. Collect the states at those vertices into a bag and apply an arbitrary function $`R` from that bag type to an answer type $`B`. For a whole-graph interpretation the list should contain each vertex once. Our statements are also meaningful with repeated vertices. They then describe precisely the weighting caused by repetition. There is no implicit division by the number of vertices.

The readout phase in \[C-MP\] and the injective graph readout studied in \[C-Xu\] motivate allowing the readout to retain different amounts of information. First we will give the strongest possible answer for an unrestricted readout. Then we will work through the information loss of particular numerical rules.
-/

def collect (x : V → A) (s : List V) : Bag A :=
  encode x (bag s)

def predict (L : Net F) (G : Graph V) (x : V → F 0)
    (s : List V) (t : Nat) (R : Bag (F t) → B) : B :=
  R (collect (state L G x t) s)

/-!
## Invariance at the output

*Theorem 20.1.* Suppose a vertex map respects the neighborhoods and the initial features. If its image of the source inspection list is a permutation of the target inspection list, the predictions coincide for every shared network, depth and readout.

*Proof.* By Theorem 18.2 the source field is the target field composed with the vertex map. Mapping the source inspection bag through this composite is the same as first mapping its vertices to the target and then gathering target states. The intermediate bag is exactly that represented by the target inspection list, by the permutation hypothesis. Thus the two state bags agree and applying the shared readout gives equality.

*Lean.* collectComp, predictTransport.
-/

theorem collectComp (x : V → A) (f : A → B)
    (s : List V) :
    collect (f ∘ x) s = encode f (collect x s) :=
  (encodeComp x f (bag s)).symm

theorem predictTransport (L : Net F)
    {G : Graph V} {H : Graph W} {f : V → W}
    (e : Transports G H f)
    (x : V → F 0) (y : W → F 0)
    (a : ∀ v, x v = y (f v))
    (s : List V) (r : List W) (b : (s.map f).Perm r)
    (t : Nat) (R : Bag (F t) → B) :
    predict L G x s t R = predict L H y r t R := by
  have h : state L G x t = state L H y t ∘ f :=
    funext (transportState L e a t)
  unfold predict collect
  rw [h, ← encodeComp, encodeList, bagEq.mpr b]

/-!
*Theorem 20.2.* The bags of depth-$`t` colors on two inspection lists are equal exactly when every network with every common label encoding and every bag readout produces equal predictions on the two inputs.

*Proof.* Factor the final state field through the color field by Theorem 19.2. The state bag is obtained by pointwise decoding of the color bag. Equal color bags give equal state bags and hence equal predictions. Conversely, ask for the color network with identity label encoding. Use the color bag itself as the answer type and the identity function as readout. Equality of these predictions is the required equality of bags.

*Lean.* readCriterion.
-/

def sameAnswers (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A)
    (s : List V) (r : List W) (t : Nat) : Prop :=
  ∀ (T : Nat → Type) (L : Net T) (e : A → T 0)
    (D : Type) (R : Bag (T t) → D),
    predict L G (e ∘ x) s t R =
      predict L H (e ∘ y) r t R

theorem readCriterion (G : Graph V) (H : Graph W)
    (x : V → A) (y : W → A)
    (s : List V) (r : List W) (t : Nat) :
    collect (color G x t) s = collect (color H y t) r
    ↔ sameAnswers G H x y s r t := by
  constructor
  · intro h T L e D R
    unfold predict
    rw [factorState, factorState, collectComp,
      collectComp, h]
  · intro h
    exact h (Color A) (palette A) id (Bag (Color A t)) id

/-!
## Summing a numerical feature

The identity readout in the converse has a large answer type. A scalar model may instead use the sum of nonnegative integer counts, perhaps after encoding the states by a function chosen for the task. Define the total of a list by adding its first value to the total of its tail, with value zero for the empty list.

*Proposition 20.3.* The total is a function of the bag. Concatenating two representing lists adds their totals. On a bag with $`d` identical entries of value $`a` the total is $`da`.

*Proof.* Induct on the derivation of the permutation. The empty lists have equal totals. Adding the same first value preserves equality, swapping two entries uses commutativity and associativity of addition, and composing two permutations uses transitivity. Thus the total lifts to bags. For concatenation induct on the first list, adding the common head to the induction equality. For repeated entries induct on the number of copies, adding one more $`a` and using the successor multiplication identity.

*Lean.* massPerm, sumList, massAppend, sumCopies.
-/

def mass : List Nat → Nat
  | [] => 0
  | a :: s => a + mass s

theorem massPerm : Symmetric mass := by
  intro u v h
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [mass, ih]
  | swap a b s =>
    simp only [mass]
    omega
  | trans _ _ ih ik => exact ih.trans ik

def sumBag : Bag Nat → Nat := liftBag mass massPerm

theorem sumList (s : List Nat) :
    sumBag (bag s) = mass s := rfl

theorem massAppend (s r : List Nat) :
    sumBag (bag (s ++ r)) =
    sumBag (bag s) + sumBag (bag r) := by
  simp only [sumList]
  induction s with
  | nil => simp [mass]
  | cons a s ih =>
    simp only [List.cons_append, mass, ih, Nat.add_assoc]

theorem sumCopies (d a : Nat) :
    sumBag (bag (List.replicate d a)) = d * a := by
  rw [sumList]
  induction d with
  | zero => simp [mass]
  | succ d ih =>
    rw [List.replicate_succ, mass, ih, Nat.succ_mul]
    omega

/-!
In a graph pipeline the pointwise encoding just before pooling can matter as much as the pooling rule. The following exercises specify concrete constraints on the encoder. They concern fixed features reaching the readout. They should not be read as impossibility statements about arbitrary learned encoders.

## Exercises

*Exercise 20.1.* Find two different bags of equal size with equal raw sum. Exhibit an encoder into natural numbers such that summing the encoded messages separates the same pair.

*Hint.* Use the two ways to distribute two units among two positions and try squaring.

*Solution 20.1.* Use the lists $`(0,2)` and $`(1,1)`. They have two entries each, both with total two. The histogram at zero is one in the first and zero in the second, ruling out equality of bags. Squaring every entry gives totals four and two. The distinction is recovered by changing the single-message function while retaining sum pooling.

*Lean.* squareSeparates.
-/

theorem squareSeparates :
    let u := bag [0,2]
    let v := bag [1,1]
    let f := fun x : Nat => x*x
    u ≠ v ∧ size u = size v ∧ sumBag u = sumBag v ∧
    sumBag (encode f u) ≠ sumBag (encode f v) := by
  dsimp only
  refine ⟨?_,rfl,rfl,?_⟩
  · intro h
    have t := congrArg (hist 0) h
    exact (by decide : (1 : Nat) ≠ 0) t
  · exact (by decide : (4 : Nat) ≠ 2)

/-!
*Exercise 20.2.* Let the input features be arbitrary. Compare any list $`s` and its doubled list $`s` concatenated with itself. Prove equality of their average encoded values by cross multiplication, for every natural-valued encoder. For nonempty $`s` show that the underlying bags still differ.

*Hint.* Keep the numerator and denominator separate. This avoids a division convention at the empty bag.

*Solution 20.2.* Pointwise encoding distributes over concatenation, so Proposition 20.3 doubles the numerator. The length of a concatenation is the sum of the lengths, doubling the denominator. Cross multiplication gives equality. If the original list has positive length, doubling gives a different length, which equality of the bags would forbid. This is an obstruction to recovering absolute multiplicity from an average, even if the encoder is chosen freely.

*Lean.* doubledMean, doubledDistinct.
-/

theorem doubledMean (s : List A) (f : A → Nat) :
    sumBag (encode f (bag (s ++ s))) * s.length =
    sumBag (encode f (bag s)) * (s ++ s).length := by
  simp only [encodeList, List.map_append, massAppend,
    List.length_append, Nat.add_mul, Nat.mul_add]

theorem doubledDistinct (s : List A)
    (h : 0 < s.length) :
    bag (s ++ s) ≠ bag s := by
  intro e
  have t := (bagEq.mp e).length_eq
  rw [List.length_append] at t
  omega


/-!
# 21. Two regular graphs through the same network

An empirical comparison sometimes gives nearly identical graph embeddings for two inputs even after many rounds of training. One explanation is a poor choice of parameters. Another is a limitation shared by every choice of parameters in the architecture. To distinguish these explanations we need a pair on which the second claim can be stated with all its quantifiers intact.

This chapter constructs such inputs. One is a cycle with six vertices. The other consists of two triangles. We specify every neighbor list, check the local graph conditions, and show that unrestricted layers in our model give identical predictions on the two graphs when all initial vertex features are the same. Chapter 22 will use another architecture to distinguish the same inputs. The question of how local graph networks handle substructure counts is studied in \[C-Count\].

## A common recurrence

Say that $`G` is $`d`-regular if each incoming list has length $`d`. In this definition repeated occurrences count towards degree. Define a scalar sequence of states $`a_t`, with the word scalar referring here to one state rather than an entire field. Its values may themselves be vectors or structured objects. Start from a chosen $`a_0` and put

$$`a_{t+1}=L_t(a_t,[a_t,\ldots,a_t])`

where the bag has $`d` copies. This recurrence has no vertex argument.
-/

def Regular (G : Graph V) (d : Nat) : Prop :=
  ∀ v, (G v).length = d

def copies (d : Nat) (a : A) : Bag A :=
  bag (List.replicate d a)

def traceState (L : Net F) (d : Nat) (a : F 0) :
    (t : Nat) → F t
  | 0 => a
  | t+1 => L t (traceState L d a t)
        (copies d (traceState L d a t))

/-!
*Lemma 21.1.* Collecting a constant field over a list of length $`d` gives $`d` copies of the constant. Consequently on a $`d`-regular graph the field of network states from constant input $`a_0` is constant at each depth $`t` with value $`a_t`.

*Proof.* Mapping a constant function over a list produces a list of the same length with the constant in every position. Collect its bag. The incoming bag at any vertex is an instance with the neighbor list as the inspection list. Now induct on depth. The initial field is constant by assumption. Substitute the constant field at time $`t` into the update. The first input is $`a_t` and the second is its bag of $`d` copies by regularity. This is precisely the recurrence, independently of the chosen vertex.

*Lean.* collectFlat, inboxFlat, flatState.
-/

theorem collectFlat (s : List V) (a : A) :
    collect (fun _ => a) s = copies s.length a := by
  unfold collect copies
  rw [encodeList, List.map_const']

theorem inboxFlat (G : Graph V) (d : Nat)
    (h : Regular G d) (a : A) (v : V) :
    inbox G (fun _ => a) v = copies d a := by
  change collect (fun _ => a) (G v) = _
  rw [collectFlat, h v]

theorem flatState (L : Net F) (G : Graph V)
    (d : Nat) (h : Regular G d) (a : F 0)
    (t : Nat) :
    state L G (fun _ => a) t =
      fun _ => traceState L d a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    simp only [state, ih, inboxFlat G d h, traceState]

/-!
*Theorem 21.2.* Fix a network and a readout. On any two $`d`-regular graphs with common constant initial state, any two equally long inspection lists give equal predictions at every depth. Conversely, if the lengths differ there is a readout giving unequal predictions regardless of the state fields.

*Proof.* By Lemma 21.1 the first list gives a bag of copies of $`a_t` with multiplicity its length. The second gives a bag of copies of the same $`a_t` and the same length. Applying the readout proves equality. For the converse take bag size as the answer. By Proposition 17.2 gathering states does not change the size of the inspection bag, so the two different lengths are returned.

*Lean.* flatRead, sameRegular, sizeReads, lengthSeparates.
-/

theorem flatRead (L : Net F) (G : Graph V)
    (d : Nat) (h : Regular G d) (a : F 0)
    (s : List V) (t : Nat) (R : Bag (F t) → B) :
    predict L G (fun _ => a) s t R =
      R (copies s.length (traceState L d a t)) := by
  unfold predict
  rw [flatState L G d h, collectFlat]

theorem sameRegular (L : Net F)
    (G : Graph V) (H : Graph W) (d : Nat)
    (g : Regular G d) (h : Regular H d)
    (a : F 0) (s : List V) (r : List W)
    (e : s.length = r.length) (t : Nat)
    (R : Bag (F t) → B) :
    predict L G (fun _ => a) s t R =
    predict L H (fun _ => a) r t R := by
  rw [flatRead L G d g, flatRead L H d h, e]

theorem sizeReads (x : V → A) (s : List V) :
    size (collect x s) = s.length :=
  sizeEncode x (bag s)

theorem lengthSeparates (x : V → A) (y : W → A)
    (s : List V) (r : List W)
    (e : s.length ≠ r.length) :
    size (collect x s) ≠ size (collect y r) := by
  rw [sizeReads, sizeReads]
  exact e

/-!
## Specifying the two inputs

Use six vertex names $`a,b,c,d,e,f`. The first adjacency table follows the circular order $`a,b,c,d,e,f` in both directions. The second uses all pairs within each of the triples $`(a,b,c)` and $`(d,e,f)`. The written order in each row only specifies a representative for the neighborhood bag. Use the inspection list containing the six vertices in the displayed order.
-/

inductive Site where
  | a | b | c | d | e | f
  deriving DecidableEq

def sites : List Site := [.a,.b,.c,.d,.e,.f]

def ringSix : Graph Site
  | .a => [.b,.f]
  | .b => [.c,.a]
  | .c => [.d,.b]
  | .d => [.e,.c]
  | .e => [.f,.d]
  | .f => [.a,.e]

def twoThrees : Graph Site
  | .a => [.b,.c]
  | .b => [.c,.a]
  | .c => [.a,.b]
  | .d => [.e,.f]
  | .e => [.f,.d]
  | .f => [.d,.e]

def SimpleRows (G : Graph V) : Prop :=
  (∀ v, v ∉ G v ∧ (G v).Nodup) ∧
  ∀ v w, w ∈ G v ↔ v ∈ G w

/-!
*Example 21.3.* The inspection list covers all vertices without repetitions. Both tables have no loops, no repeated neighbors, symmetric adjacency and degree two at every vertex. With a common constant initial state they give the same graph prediction for any network, any depth and any readout in Chapter 20.

*Proof.* Membership of each of the six constructors in the inspection list and absence of repetitions are finite equality checks. For each adjacency table inspect all six rows for length, absence of the row label and distinctness of the two entries. For symmetry check each ordered pair of row and column labels against the reversed pair. The formal proof performs these finite tests by reduction. Theorem 21.2 now applies with $`d=2` and the same list on both sides.

*Lean.* allSites, ringRows, tripleRows, ringDegree, tripleDegree, blindPair.
-/

theorem allSites :
    sites.Nodup ∧ ∀ v : Site, v ∈ sites := by
  constructor
  · decide
  · intro v
    cases v <;> decide

theorem ringRows : SimpleRows ringSix := by
  constructor
  · intro v
    cases v <;> decide
  · intro v w
    cases v <;> cases w <;> decide

theorem tripleRows : SimpleRows twoThrees := by
  constructor
  · intro v
    cases v <;> decide
  · intro v w
    cases v <;> cases w <;> decide

theorem ringDegree : Regular ringSix 2 := by
  intro v
  cases v <;> rfl

theorem tripleDegree : Regular twoThrees 2 := by
  intro v
  cases v <;> rfl

theorem blindPair (L : Net F) (a : F 0) (t : Nat)
    (R : Bag (F t) → B) :
    predict L ringSix (fun _ => a) sites t R =
    predict L twoThrees (fun _ => a) sites t R :=
  sameRegular L ringSix twoThrees 2
    ringDegree tripleDegree a sites sites rfl t R

/-!
This comparison fixes what the learner receives. It does not put the original table into the readout, supply pairwise states, or give different initial identifiers to different sites. Testing a classifier on this pair can help locate a discrepancy between the stated architecture and its implementation. A difference in reported predictions invites checking the input features, use of position, graph preprocessing and the readout interface before interpreting the difference as evidence of a training effect.

*Figure 21. Identical local degrees.*

Start every vertex with the same label. Compare one inbox on each side before applying Theorem 21.2 to an arbitrary depth.

## Exercises

*Exercise 21.1.* Suppose an application saves a graph summary after each round and hands the entire sequence to an arbitrary postprocessor. Can the additional access distinguish the two tables under the same constant initialization? Allow a different summary function at each depth.

*Hint.* Compare the two functions from depths to summaries.

*Solution 21.1.* At each depth use the prescribed summary as the readout in Example 21.3. This gives pointwise equality at every argument of the two functions from depth to summary. Function extensionality identifies the two functions themselves. Any common postprocessor of that function gives the same result.

*Lean.* historyBlind.
-/

theorem historyBlind (L : Net F) (a : F 0)
    (R : (t : Nat) → Bag (F t) → B)
    (post : (Nat → B) → C) :
    post (fun t =>
      predict L ringSix (fun _ => a) sites t (R t)) =
    post (fun t =>
      predict L twoThrees (fun _ => a) sites t (R t)) :=
  congrArg post (funext (fun t => blindPair L a t (R t)))

/-!
*Exercise 21.2.* Construct a single-vertex graph allowing repeated loops and a map from any $`d`-regular graph to it satisfying the local transport condition of Chapter 18.

*Hint.* The target has one name but must accept $`d` occurrences.

*Solution 21.2.* Give the unique vertex of the unit type an incoming list with $`d` copies of itself. The map sends every source vertex to the unique target vertex. The image of each incoming list consists of that many copies because the list has length $`d`. Thus it equals the prescribed list even before passing to bags. This provides another way to compare local states without constructing a bijection.

*Lean.* collapseRegular.
-/

def oneSite (d : Nat) : Graph Unit :=
  fun _ => List.replicate d ()

theorem collapseRegular (G : Graph V) (d : Nat)
    (h : Regular G d) :
    Transports G (oneSite d) (fun _ => ()) := by
  intro v
  rw [List.map_const', h]
  exact List.Perm.refl _


/-!
# 22. Remembering a second vertex

The network in Chapter 21 cannot distinguish the two inspection lists with constant initialization. We now change the input to a state. Instead of storing one value for a vertex, store one value for each ordered pair of vertices. Let the first coordinate be the current location and the second a reference that is held fixed during an update. This change allows the layer to ask whether a route returns to the place where it began.

Higher-order features are studied in \[C-WL\], while \[C-Count\] examines counting tasks for several graph architectures. The model here is a particular recurrence with access to the neighborhood list of its first coordinate and to equality between its two coordinates. Its updates need not coincide with the higher-order layers considered in either paper. Our objective is an explicit separation with an exact explanation of the extra information used.

## Endpoint lists and pair states

Define a list $`E_t(v)` of endpoints by starting with the singleton list containing $`v`. For the next step, visit the occurrences of $`u` in $`G(v)` and concatenate their lists $`E_t(u)`, including all repetitions. An occurrence is a walk choice, so this is enumeration with multiplicities. The direction of traversal follows the incoming lists. The construction allows immediate reversals and repeated vertices.

Define the pair state $`P_t(v,w)` using natural numbers. Start with the indicator of $`v=w`. To update, keep $`w` fixed and sum the old states $`P_t(u,w)` over the occurrences of $`u` in $`G(v)`. We require decidable equality of vertex names to initialize the indicator. The calculation uses no ordering of those names.
-/

def endpoints (G : Graph V) : Nat → V → List V
  | 0 => fun v => [v]
  | t+1 => fun v => (G v).flatMap (endpoints G t)

def pairState [DecidableEq V] (G : Graph V) :
    Nat → V → V → Nat
  | 0 => fun v w => if v = w then 1 else 0
  | t+1 => fun v w =>
      mass ((G v).map (fun u => pairState G t u w))

/-!
*Theorem 22.1.* The pair state $`P_t(v,w)` is the number of occurrences of $`w` in the endpoint list $`E_t(v)`.

*Proof.* First, the number of occurrences of a fixed value in a concatenation of a list of lists is the sum of its counts in the individual lists. Induct on the outer list. The empty case is zero. The first list contributes its own count by the count rule for appending two lists, and the remaining count follows by induction. Now induct on depth. The length-zero singleton has count one or zero according to the equality test. For a positive length use the concatenation formula on the neighbor list. Replace each resulting count by the pair state at the preceding depth using the induction hypothesis. This gives the required sum.

*Lean.* countCollect, pairCounts.
-/

theorem countCollect [DecidableEq W] (s : List V)
    (f : V → List W) (w : W) :
    (s.flatMap f).count w =
      mass (s.map (fun v => (f v).count w)) := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    rw [List.flatMap_cons, List.count_append, ih,
      List.map_cons, mass]

theorem pairCounts [DecidableEq V] (G : Graph V)
    (t : Nat) (v w : V) :
    pairState G t v w = (endpoints G t v).count w := by
  induction t generalizing v with
  | zero =>
    by_cases h : v = w
    · subst w
      simp [pairState, endpoints]
    · simp [pairState, endpoints, h]
  | succ t ih =>
    simp only [pairState, endpoints, countCollect, ih]

/-!
## A symmetry proof for the larger state space

We will require a map $`f` that respects neighborhoods and reflects equality, meaning $`f(v)=f(w)` implies $`v=w`. The second condition is essential to the proof at depth zero. It was absent from the transport theorem for ordinary message passing. The reference coordinate equips a pair with information its two individual vertex names need not reveal separately.

*Theorem 22.2.* For any such map, all pair states agree after applying the map to both arguments. Consequently summing the diagonal state over an inspection list gives an invariant whenever the mapped list is a permutation of the target inspection list.

*Proof.* At depth zero, identical arguments give identical images, and equality reflection rules out new coincidences. At the successor step use the induction hypothesis for every sender paired with the reference. Its transformed contribution is the target pair state at the transformed sender and reference. Mapping this last function over the neighborhood permutation gives a permutation of lists of natural numbers. Their totals agree by Proposition 20.3. This proves the pair statement. For the diagonal sum, specialize the pair equality to a repeated argument and repeat the same summation argument on the inspection permutation.

*Lean.* mappedMass, pairTransport, closedTransport.
-/

def Reflects (f : V → W) : Prop :=
  ∀ v w, f v = f w → v = w

theorem mappedMass (s : List V) (r : List W)
    (f : V → W) (e : (s.map f).Perm r)
    (x : V → Nat) (y : W → Nat)
    (h : ∀ u, x u = y (f u)) :
    mass (s.map x) = mass (r.map y) := by
  have p : x = y ∘ f := funext h
  rw [p, ← List.map_map]
  exact massPerm _ _ (e.map y)

theorem pairTransport [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {f : V → W}
    (e : Transports G H f) (i : Reflects f)
    (t : Nat) (v w : V) :
    pairState G t v w = pairState H t (f v) (f w) := by
  induction t generalizing v with
  | zero =>
    by_cases h : v = w
    · subst w
      simp [pairState]
    · have b : f v ≠ f w := fun a => h (i _ _ a)
      simp [pairState, h, b]
  | succ t ih =>
    simp only [pairState]
    exact mappedMass _ _ f (e v) _ _ ih

def closedSum [DecidableEq V] (G : Graph V)
    (s : List V) (t : Nat) : Nat :=
  mass (s.map (fun v => pairState G t v v))

theorem closedTransport [DecidableEq V] [DecidableEq W]
    {G : Graph V} {H : Graph W} {f : V → W}
    (e : Transports G H f) (i : Reflects f)
    (t : Nat) (s : List V) (r : List W)
    (h : (s.map f).Perm r) :
    closedSum G s t = closedSum H r t :=
  mappedMass s r f h _ _ (fun v =>
    pairTransport e i t v v)

/-!
## Separating the two inputs

*Theorem 22.3.* At every vertex the diagonal state after three rounds is zero in the six-cycle and two in the pair of triangles. The corresponding graph scores are zero and twelve. There is no equality-reflecting map from the six-cycle to the pair of triangles satisfying the neighborhood transport condition.

*Proof.* Evaluate the recursion for three steps at each of the six possible starting names in each table. In the cycle none of the enumerated choices returns. In the other table two choices at each site return. These are finite evaluations of the pair recursion, with all vertex cases included. Summation over the inspection list gives the stated scores. If a map satisfying the two conditions existed, Theorem 22.2 applied to a single repeated argument would equate zero with two. No assumption about the image of the inspection list is needed for this last contradiction.

*Lean.* ringReturns, tripleReturns, scorePair, noEmbedding.
-/

theorem ringReturns (v : Site) :
    pairState ringSix 3 v v = 0 := by
  cases v <;> decide

theorem tripleReturns (v : Site) :
    pairState twoThrees 3 v v = 2 := by
  cases v <;> decide

theorem scorePair :
    closedSum ringSix sites 3 = 0 ∧
    closedSum twoThrees sites 3 = 12 := by
  decide

theorem noEmbedding (f : Site → Site)
    (e : Transports ringSix twoThrees f) :
    ¬ Reflects f := by
  intro i
  have h := pairTransport e i 3 .a .a
  rw [ringReturns, tripleReturns] at h
  exact (by decide : (0 : Nat) ≠ 2) h

/-!
*Figure 22. Following a return to its origin.*

The red vertex is the reference in a pair state. The arrows on one triangle mark a closed walk. Theorem 22.3 counts both orientations.

## Exercises

*Exercise 22.1.* Can a choice of depth, initial constant, ordinary network and natural-valued readout compute the three-step closed score correctly on both of our graphs?

*Hint.* Compare the two demanded scalar outputs with Example 21.3.

*Solution 22.1.* Suppose both equations were satisfied. The ordinary architecture must return equal values on both graphs for any such common choice. Substituting the two proposed scores and evaluating by Theorem 22.3 forces zero to equal twelve. Thus at least one target is missed for every choice of the ordinary network.

*Lean.* noOrdinaryCount.
-/

theorem noOrdinaryCount (L : Net F) (a : F 0)
    (t : Nat) (R : Bag (F t) → Nat) :
    ¬ (predict L ringSix (fun _ => a) sites t R =
          closedSum ringSix sites 3 ∧
       predict L twoThrees (fun _ => a) sites t R =
          closedSum twoThrees sites 3) := by
  rintro ⟨h,k⟩
  have e := blindPair L a t R
  rw [h,k,scorePair.1,scorePair.2] at e
  exact (by decide : (0 : Nat) ≠ 12) e

/-!
*Exercise 22.2.* Test whether checking the closed sums at depths zero, one and two would have sufficed to distinguish the witness graphs. Give the values on both inputs.

*Hint.* Start with the equality indicator and expand just the updates that are needed.

*Solution 22.2.* At depth zero the six diagonal terms give six on each input. At one step all six diagonal terms are zero in each table. At two steps each site has two choices returning along an incident edge, giving twelve in each graph. The three scores agree. The following finite computation checks the entire triple of totals on both tables.

*Lean.* shortScores.
-/

def firstScores (G : Graph Site) : List Nat :=
  [closedSum G sites 0, closedSum G sites 1,
   closedSum G sites 2]

theorem shortScores :
    firstScores ringSix = [6,0,12] ∧
    firstScores twoThrees = [6,0,12] := by
  decide


/-!
*Exercise 22.3.* Is equality reflection dispensable in Theorem 22.2? Give a neighborhood-preserving map for which the one-step return state changes.

*Hint.* Collapse the six-cycle to the graph of Exercise 21.2.

*Solution 22.3.* Send every vertex of the cycle to the single vertex with two incoming loops. The cycle is two-regular, so Exercise 21.2 proves local transport. At the first site of the cycle neither neighbor is the site itself. The return count after one step is zero. At the target both occurrences are the reference vertex, and the count is two. Thus the extra equality information in a pair state requires a stronger compatibility condition than the previous vertex update.

*Lean.* collapseChangesPair.
-/

theorem collapseChangesPair :
    Transports ringSix (oneSite 2) (fun _ => ()) ∧
    pairState ringSix 1 .a .a = 0 ∧
    pairState (oneSite 2) 1 () () = 2 := by
  refine ⟨collapseRegular _ _ ringDegree, ?_⟩
  decide

/-!
# 23. A perturbation can arrive many times

Symmetry answers a question about exact equality. Sensor data and embeddings also pose a question about approximate equality. If each initial feature changes slightly, how much could the output change? At a vertex with many incident edges, the same systematic shift may arrive from every direction. An averaging rule and a sum rule can have quite different sensitivities to such a shift.

The graph stability literature considers several choices of what to perturb. For instance \[C-Stab\] discusses perturbations of graph operators under restrictions on filters. Here the graph itself is fixed, including all edge multiplicities. Only the initial scalar features change. This makes it possible to calculate a worst-case amplification with elementary order inequalities and to ask when it is attained. We work over rational numbers throughout this chapter and the next. This is exact arithmetic, with no errors from rounding the layer outputs.

## A two-sided error budget

Write $`x\sim_r y` if $`x\le y+r` and $`y\le x+r`. The radius for a field is uniform over its vertices. An aggregate is formed by adding the scalar contributions of a list with repetitions. Define the rectifier $`P(z)` to be $`z` for $`z\ge0` and zero otherwise. We will first obtain separate rules for each of these operations.
-/

def Close (r x y : Rat) : Prop :=
  x ≤ y + r ∧ y ≤ x + r

def Near (r : Rat) (x y : V → Rat) : Prop :=
  ∀ v, Close r (x v) (y v)

def addAll : List Rat → Rat
  | [] => 0
  | a :: s => a + addAll s

def rectify (z : Rat) : Rat :=
  if 0 ≤ z then z else 0

/-!
*Lemma 23.1.* Two close pairs with radii $`r` and $`s` give sums close at radius $`r+s`. Scaling by $`a\ge0` multiplies the radius by $`a`. Rectification preserves every nonnegative error budget. Increasing a radius preserves the two-sided inequality.

*Proof.* Add corresponding one-sided inequalities for the two pairs and collect the radii. Multiplication by a nonnegative scalar preserves the direction of each inequality, after which distributivity gives the new radius. For rectification, when both values are nonnegative the inequalities are unchanged. When both are negative the new values are both zero. In a mixed case the positive value was bounded by the negative value plus the radius, hence by the radius alone, and the reverse bound follows from nonnegativity. Increasing the right side of each inequality establishes the last claim.

*Lean.* closeAdd, closeScale, closeGate, closeLarger.
-/

theorem closeAdd {r s x y u v : Rat}
    (h : Close r x y) (k : Close s u v) :
    Close (r+s) (x+u) (y+v) := by
  unfold Close at *
  grind

theorem closeScale {r x y : Rat} (a : Rat)
    (ha : 0 ≤ a) (h : Close r x y) :
    Close (a*r) (a*x) (a*y) := by
  have u := Rat.mul_le_mul_of_nonneg_left h.1 ha
  have v := Rat.mul_le_mul_of_nonneg_left h.2 ha
  unfold Close
  grind

theorem closeGate {r x y : Rat}
    (hr : 0 ≤ r) (h : Close r x y) :
    Close r (rectify x) (rectify y) := by
  unfold Close at *
  unfold rectify
  split <;> split <;> grind

theorem closeLarger {r s x y : Rat}
    (h : Close r x y) (e : r ≤ s) : Close s x y := by
  unfold Close at *
  grind

/-!
*Lemma 23.2.* The rational total is invariant under permutation, hence defines a bag readout. If two fields are close with radius $`r`, summing them separately over the same list of length $`d` gives values close with radius $`dr`. This applies in particular to each incoming bag. If the list consists of a constant field with value $`a`, its total is $`da`.

*Proof.* For symmetry use induction on the permutation, preserving equality under a common head, exchanging two adjacent summands by addition laws and composing equalities. For the error rule induct on the inspection list. At length zero both sums vanish. In a nonempty list the heads agree within $`r` and the tails within the previous length times $`r`. Lemma 23.1 adds these radii, giving the successor formula. The constant-field rule uses the same induction with exact addition at the head.

*Lean.* addPerm, sumNear, inboxNear, sumConstant.
-/

theorem addPerm : Symmetric addAll := by
  intro u v h
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [addAll, ih]
  | swap a b s =>
    simp only [addAll]
    grind
  | trans _ _ h k => exact h.trans k

def total : Bag Rat → Rat := liftBag addAll addPerm

theorem sumNear (s : List V) {x y : V → Rat}
    {r : Rat} (h : Near r x y) :
    Close ((s.length : Rat)*r)
      (total (collect x s)) (total (collect y s)) := by
  change Close _ (addAll (s.map x)) (addAll (s.map y))
  induction s with
  | nil =>
    simp only [List.length_nil, List.map_nil, addAll]
    unfold Close
    grind
  | cons v s ih =>
    simp only [List.length_cons, List.map_cons, addAll]
    have e : ((s.length + 1 : Nat) : Rat) * r =
        r + (s.length : Rat)*r := by grind
    rw [e]
    exact closeAdd (h v) ih

theorem inboxNear (G : Graph V) {d r : Rat}
    (hd : ∀ v, ((G v).length : Rat) ≤ d)
    {x y : V → Rat} (hr : 0 ≤ r)
    (h : Near r x y) (v : V) :
    Close (d*r) (total (inbox G x v))
      (total (inbox G y v)) :=
  closeLarger (sumNear (G v) h)
    (Rat.mul_le_mul_of_nonneg_right (hd v) hr)

theorem sumConstant (s : List V) (a : Rat) :
    total (collect (fun _ => a) s) =
      (s.length : Rat)*a := by
  change addAll (s.map (fun _ => a)) = _
  induction s with
  | nil =>
    simp only [List.map_nil, List.length_nil, addAll]
    grind
  | cons v s ih =>
    simp only [List.map_cons, addAll, List.length_cons]
    rw [ih]
    grind

/-!
## Depth and degree in one formula

Consider the update with nonnegative coefficients $`a,b` shared across all rounds,

$$`x'(v)=P\left(a x(v)+b\sum_{u\in G(v)} x(u)\right).`

Let the rational number $`D\ge0` be an upper bound on all list lengths. Define $`K=a+bD`. The term involving $`a` carries the receiver's old value and the term involving $`b` collects the neighbors. We use a fixed layer here in order to expose the effect of repeated applications.
-/

abbrev Scalars (_ : Nat) := Rat

def gateNet (a b : Rat) : Net Scalars :=
  fun _ x w => rectify (a*x + b*total w)

def evolve (a b : Rat) (G : Graph V)
    (x : V → Rat) (t : Nat) : V → Rat :=
  state (gateNet a b) G x t

theorem evolveNext (a b : Rat) (G : Graph V)
    (x : V → Rat) (t : Nat) (v : V) :
    evolve a b G x (t+1) v =
    rectify (a * evolve a b G x t v +
      b * total (inbox G (evolve a b G x t) v)) := rfl

/-!
*Theorem 23.3.* For the stated layer and degree bound, two initial fields close at radius $`r\ge0` yield states close at radius $`K^t r` at depth $`t`.

*Proof.* The gain $`K` is nonnegative. In one layer, the old receiver contributes at most $`ar` to the new error. The aggregate contributes at most $`bDr` by Lemma 23.2 and nonnegative scaling. Add the bounds and apply the rectifier rule. The result is $`Kr`. Starting from the initial radius, induction on the number of layers now multiplies the radius by $`K` at every step. All intermediate radii are nonnegative by the hypotheses.

*Lean.* evolveNext, singleGain, depthGain.
-/

theorem singleGain (G : Graph V) {a b d r : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (deg : ∀ v, ((G v).length : Rat) ≤ d)
    {x y : V → Rat} (hr : 0 ≤ r) (e : Near r x y)
    (v : V) :
    Close ((a+b*d)*r)
      (rectify (a*x v + b*total (inbox G x v)))
      (rectify (a*y v + b*total (inbox G y v))) := by
  have t := closeScale b hb (inboxNear G deg hr e v)
  have h := closeAdd (closeScale a ha (e v)) t
  have k := Rat.add_nonneg ha (Rat.mul_nonneg hb hd)
  apply closeGate (Rat.mul_nonneg k hr)
  rw [show (a+b*d)*r = a*r + b*(d*r) by grind]
  exact h

theorem depthGain (G : Graph V) {a b d r : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (deg : ∀ v, ((G v).length : Rat) ≤ d)
    {x y : V → Rat} (hr : 0 ≤ r)
    (e : Near r x y) (t : Nat) :
    Near ((a+b*d)^t * r)
      (evolve a b G x t) (evolve a b G y t) := by
  induction t with
  | zero =>
    rw [Rat.pow_zero, Rat.one_mul]
    exact e
  | succ t ih =>
    intro v
    have k := Rat.add_nonneg ha (Rat.mul_nonneg hb hd)
    have j : 0 ≤ (a+b*d)^t * r :=
      Rat.mul_nonneg (Rat.pow_nonneg k) hr
    rw [evolveNext, evolveNext, Rat.pow_succ]
    rw [show (a+b*d)^t * (a+b*d) * r =
      (a+b*d) * ((a+b*d)^t * r) by grind]
    exact singleGain G ha hb hd deg j ih v

/-!
## Exercises

*Exercise 23.1.* On a $`d`-regular graph start from a constant nonnegative field $`c`. Show that the upper factor in Theorem 23.3 with $`D=d` is attained when comparing this field with the zero field.

*Hint.* Track the constant values exactly before applying the gate.

*Solution 23.1.* Induct on depth. At a constant value $`z=K^t c`, the sum over each list is $`dz` by Lemma 23.2. The preactivation is $`Kz`, nonnegative since all factors are nonnegative. The rectifier leaves it unchanged, giving the next power. Substitution of zero gives the identically zero output, so the difference at every vertex is exactly $`K^t c`.

*Lean.* exactFlat, attainedGain.
-/

theorem exactFlat (G : Graph V) (d : Nat)
    (deg : Regular G d) {a b c : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (t : Nat) :
    evolve a b G (fun _ => c) t =
      fun _ => (a+b*(d : Rat))^t * c := by
  induction t with
  | zero =>
    simp only [Rat.pow_zero, Rat.one_mul]
    rfl
  | succ t ih =>
    funext v
    rw [evolveNext, ih, Rat.pow_succ]
    have massEq (z : Rat) :
        total (inbox G (fun _ => z) v) =
        (d : Rat) * z := by
      change total (collect (fun _ => z) (G v)) = _
      rw [sumConstant, deg]
    rw [massEq]
    have k := Rat.add_nonneg ha
      (Rat.mul_nonneg hb (Rat.natCast_nonneg (a := d)))
    have h : 0 ≤ (a+b*(d : Rat))^t * c :=
      Rat.mul_nonneg (Rat.pow_nonneg k) hc
    have i := Rat.mul_nonneg k h
    unfold rectify
    split <;> grind

theorem attainedGain (G : Graph V) (d : Nat)
    (deg : Regular G d) {a b c : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (t : Nat) (v : V) :
    evolve a b G (fun _ => c) t v -
      evolve a b G (fun _ => 0) t v =
      (a+b*(d : Rat))^t * c := by
  rw [exactFlat G d deg ha hb hc,
    exactFlat G d deg ha hb (Rat.le_refl (a := 0))]
  grind

/-!
*Exercise 23.2.* A readout sums the states over a fixed inspection list after depth $`t`. Derive a stability bound for the readout, including the case of a list containing repeated observations.

*Hint.* Apply the list inequality one more time.

*Solution 23.2.* Theorem 23.3 supplies the common radius $`K^t r` at the selected vertices. Lemma 23.2 then multiplies it by the length of the inspection list. The resulting budget includes every occurrence, even when several observations refer to a single vertex. No independence of their errors was required.

*Lean.* readGain.
-/

theorem readGain (G : Graph V) {a b d r : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (deg : ∀ v, ((G v).length : Rat) ≤ d)
    {x y : V → Rat} (hr : 0 ≤ r)
    (e : Near r x y) (s : List V) (t : Nat) :
    Close ((s.length : Rat) * ((a+b*d)^t*r))
      (total (collect (evolve a b G x t) s))
      (total (collect (evolve a b G y t) s)) :=
  sumNear s (depthGain G ha hb hd deg hr e t)


/-!
*Exercise 23.3.* On an arbitrary graph of degree bounded by $`D` suppose the coefficients satisfy $`a+bD=1` with the same nonnegativity hypotheses as in Theorem 23.3. Is the original error budget still valid at every depth? Does this imply strict reduction on regular graphs?

*Hint.* Simplify the depth gain and compare with the constant-field example.

*Solution 23.3.* A power of one equals one, so Theorem 23.3 gives the original budget. On a regular graph with $`D=d` the output at a constant nonnegative input is the same constant at every depth by Exercise 23.1. In particular comparing constant one to constant zero still gives difference one at each vertex. Thus the bound need not give a strict improvement even in a single nonempty regular graph.

*Lean.* unitPower, budgetPreserved, unitStill.
-/

theorem unitPower (t : Nat) : (1 : Rat)^t = 1 := by
  induction t with
  | zero => exact Rat.pow_zero _
  | succ t ih =>
    rw [Rat.pow_succ, ih, Rat.one_mul]

theorem budgetPreserved (G : Graph V)
    {a b d r : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (k : a+b*d = 1)
    (deg : ∀ v, ((G v).length : Rat) ≤ d)
    {x y : V → Rat} (hr : 0 ≤ r)
    (e : Near r x y) (t : Nat) :
    Near r (evolve a b G x t) (evolve a b G y t) := by
  have h := depthGain G ha hb hd deg hr e t
  rw [k, unitPower, Rat.one_mul] at h
  exact h

theorem unitStill (G : Graph V) (d : Nat)
    (deg : Regular G d) {a b : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : a+b*(d : Rat) = 1) (t : Nat) (v : V) :
    evolve a b G (fun _ => 1) t v -
      evolve a b G (fun _ => 0) t v = 1 := by
  rw [attainedGain G d deg ha hb (by grind), k,
    unitPower, Rat.one_mul]

/-!
# 24. When the states become too similar

An invariant predictor may still have to discriminate between vertices. In a node-classification task the goal might be to identify an exceptional component in a large population. Averaging can damp measurement error, yet the exceptional component may itself be defined by a deviation from its neighborhood. We need a way to describe how much of that deviation reaches the final representation.

Li, Han and Wu \[C-Smooth\] analyze smoothing in graph convolution and the role of the graph in its limiting behavior. We will work through a case in which every depth can be evaluated exactly. Every receiver inspects a common nonempty list $`s`. With each vertex appearing once this describes complete communication including self-messages. The formulation also allows repeated names, so the shared context can give some vertices more weight than others. In this case the distinction between individual and collective information can be expressed by a finite-depth identity.

## The effect of a shared context

For a rational field $`x` write $`T_s(x)` for its sum on the inspection list. Let $`m` denote the list length and define $`\mu_s(x)=T_s(x)/m`. We will explicitly require $`m>0` in every statement that uses cancellation of this denominator. For a rational coefficient $`a` use the layer

$$`x'(v)=a x(v)+(1-a)\mu_s(x).`

One may choose a retention coefficient between zero and one for smoothing. The algebraic identities below do not need this restriction. The network calculates the mean from the total and size of the bag, with no access to the names of its senders.
-/

def shared (s : List V) : Graph V := fun _ => s

def average (s : List V) (x : V → Rat) : Rat :=
  total (collect x s) / (s.length : Rat)

def blend (a z c : Rat) : Rat := a*z + (1-a)*c

def mixer (a : Rat) : Net Scalars :=
  fun _ z w => blend a z (total w / (size w : Rat))

def mixed (s : List V) (a : Rat) (x : V → Rat)
    (t : Nat) : V → Rat :=
  state (mixer a) (shared s) x t

/-!
*Lemma 24.1.* In the network just defined, one step at a receiver combines its old value with the common mean in the displayed proportions. Summing a field of the form $`v\mapsto a x(v)+b` over $`s` gives $`a T_s(x)+mb`. For $`m>0` its average is $`a\mu_s(x)+b`.

*Proof.* The incoming bag is the inspected field at the preceding time. Its size is $`m` by Theorem 21.2, so the layer formula gives the first statement. For the sum, induct on the inspection list. The empty sum is zero. At a new head the extra field value contributes $`a` times the old input there and one extra copy of $`b`. Adding to the tail formula gives the result. To compare averages, multiply both proposed sides by $`m`. The nonzero denominator cancels and the sum rule gives equality.

*Lean.* mixedNext, affineTotal, affineMean.
-/

theorem mixedNext (s : List V) (a : Rat) (x : V → Rat)
    (t : Nat) (v : V) :
    mixed s a x (t+1) v = blend a (mixed s a x t v)
      (average s (mixed s a x t)) := by
  change blend a (mixed s a x t v)
    (total (collect (mixed s a x t) s) /
      (size (collect (mixed s a x t) s) : Rat)) = _
  rw [sizeReads]
  rfl

theorem affineTotal (s : List V) (x : V → Rat)
    (a b : Rat) :
    total (collect (fun v => a*x v + b) s) =
    a * total (collect x s) + (s.length : Rat)*b := by
  change addAll (s.map (fun v => a*x v + b)) =
    a * addAll (s.map x) + (s.length : Rat)*b
  induction s with
  | nil =>
    simp only [List.map_nil, List.length_nil, addAll]
    grind
  | cons v s ih =>
    simp only [List.map_cons, List.length_cons, addAll]
    rw [ih]
    grind

theorem affineMean (s : List V) (x : V → Rat)
    (a b : Rat) (hs : 0 < s.length) :
    average s (fun v => a*x v + b) =
      a * average s x + b := by
  have h := Rat.ne_of_gt (Rat.natCast_pos.mpr hs)
  unfold average
  rw [affineTotal]
  have e := Rat.div_mul_cancel
    (a := total (collect x s)) h
  refine Eq.trans ?_ (Rat.mul_div_cancel h)
  congr 1
  grind

/-!
*Proposition 24.2.* For a nonempty inspection list the mean of the evolving field is exactly the initial mean at every depth.

*Proof.* At depth zero the field is unchanged. At a successor step view the contribution of the common context as the constant $`b=(1-a)\mu_s(x_t)`. Lemma 24.1 gives the new average $`a\mu_s(x_t)+(1-a)\mu_s(x_t)`, equal to the old average. The induction hypothesis gives the original mean. This argument uses the same inspection list both for calculating the context and for evaluating the average.

*Lean.* mixedField, meanPreserved.
-/

theorem mixedField (s : List V) (a : Rat)
    (x : V → Rat) (t : Nat) :
    mixed s a x (t+1) = fun v =>
      a * mixed s a x t v +
      (1-a) * average s (mixed s a x t) :=
  funext (mixedNext s a x t)

theorem meanPreserved (s : List V) (a : Rat)
    (x : V → Rat) (hs : 0 < s.length) (t : Nat) :
    average s (mixed s a x t) = average s x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [mixedField, affineMean _ _ _ _ hs, ih]
    grind

/-!
## The observable contrast at depth t

The mean tells us what happens to the common component. To study differences, consider either a vertex relative to the initial context or two vertices relative to one another. The next result gives both answers and separates the role of the nonempty-list assumption.

*Theorem 24.3.* For $`m>0` the feature at a vertex $`v` after $`t` rounds is

$$`x_t(v)=\mu_s(x)+a^t(x(v)-\mu_s(x)).`

For any inspection list, including an empty one in the formal arithmetic, two vertices satisfy

$$`x_t(v)-x_t(w)=a^t(x(v)-x(w)).`

*Proof.* The first formula at depth zero uses $`a^0=1`. For the step substitute the induction formula and the invariant mean of Proposition 24.2 into the layer. The mean terms combine into one copy of the initial mean and the remaining difference gains a factor $`a`. For the pair formula subtract the two layer evaluations before trying to compute the context. The entire shared term cancels. Thus each difference is $`a` times the preceding difference. Induction starting at the original difference proves the second equality without division by the length.

*Lean.* centeredFormula, gapFormula.
-/

theorem centeredFormula (s : List V) (a : Rat)
    (x : V → Rat) (hs : 0 < s.length)
    (t : Nat) (v : V) :
    mixed s a x t v =
      average s x + a^t * (x v - average s x) := by
  induction t with
  | zero =>
    change x v = _
    rw [Rat.pow_zero]
    grind
  | succ t ih =>
    rw [mixedNext, meanPreserved s a x hs,
      ih, Rat.pow_succ]
    unfold blend
    grind

theorem gapFormula (s : List V) (a : Rat)
    (x : V → Rat) (t : Nat) (v w : V) :
    mixed s a x t v - mixed s a x t w =
    a^t * (x v - x w) := by
  induction t with
  | zero =>
    rw [Rat.pow_zero, Rat.one_mul]
    rfl
  | succ t ih =>
    rw [mixedNext, mixedNext, Rat.pow_succ]
    unfold blend
    have h := congrArg (fun z : Rat => z*a) ih
    grind

/-!
A discrepancy can be computed across many pairs at once. For a list $`J` of ordered pairs define the energy

$$`\mathcal D_J(x)=\sum_{(v,w)\in J}(x(v)-x(w))^2 .`

The diagnostic pairs may follow the edges of a different graph, or they may come from a list of contrasts identified by a domain expert. The summation does not presume disjoint pairs.

*Corollary 24.4.* At depth $`t` the diagnostic energy is $`(a^t)^2` times its original value. In particular, at retention $`1/2` each additional round gives exactly one quarter of the preceding energy.

*Proof.* For the first claim induct on the list of pairs. The empty list has energy zero. For the head use Theorem 24.3 twice on the two factors in the square. Together with the tail formula this gives a common factor $`(a^t)^2` multiplying the whole sum. For the second claim compare the powers at $`t+1` and $`t` using the successor multiplication rule, then clear the factor four.

*Lean.* energyLaw, quarterEnergy.
-/

def energy (x : V → Rat) : List (V × V) → Rat
  | [] => 0
  | (v,w) :: t =>
      (x v - x w) * (x v - x w) + energy x t

theorem energyLaw (s : List V) (a : Rat)
    (x : V → Rat) (t : Nat) (j : List (V × V)) :
    energy (mixed s a x t) j =
      (a^t * a^t) * energy x j := by
  induction j with
  | nil =>
    simp only [energy]
    grind
  | cons e j ih =>
    obtain ⟨v,w⟩ := e
    rw [energy, energy, gapFormula, ih]
    grind

theorem quarterEnergy (s : List V) (x : V → Rat)
    (t : Nat) (j : List (V × V)) :
    4 * energy (mixed s (1/2) x (t+1)) j =
        energy (mixed s (1/2) x t) j := by
  rw [energyLaw, energyLaw, Rat.pow_succ]
  grind

/-!
This diagnostic asks what is left of pairwise variation. Its relationship to prediction quality depends on the task. A learner trained to predict a property of the shared context may deliberately discard differences that a learner trained on exceptional vertices needs to retain. The next exercises separate exact equality, which is insensitive to the unit of measurement, from attenuation, which can matter to a downstream numerical layer.

*Figure 24. Mixing toward a common mean.*

The illustration uses three scalar states and a retention coefficient of one half. Horizontal position counts layers. Look at the separation of the outer states and compare it with the unchanged central state.

## Exercises

*Exercise 24.1.* Set the retention to zero and use a nonempty inspection list. Determine the entire field at every positive depth. Compare two initial fields with the same average.

*Hint.* Evaluate the last update after invoking invariance of the mean.

*Solution 24.1.* At time $`t+1` the coefficient of the receiver is zero and the coefficient of the context is one. The context at time $`t` is the original average, so all receivers have this value. Two inputs with equal initial averages give identical fields at every positive depth by equality at each receiver.

*Lean.* collapseZero, sameMeanCollapse.
-/

theorem collapseZero (s : List V) (x : V → Rat)
    (hs : 0 < s.length) (t : Nat) :
    mixed s 0 x (t+1) = fun _ => average s x := by
  funext v
  rw [mixedNext, meanPreserved s 0 x hs]
  unfold blend
  grind

theorem sameMeanCollapse (s : List V) (x y : V → Rat)
    (hs : 0 < s.length) (t : Nat)
    (h : average s x = average s y) :
    mixed s 0 x (t+1) = mixed s 0 y (t+1) := by
  rw [collapseZero s x hs, collapseZero s y hs, h]

/-!
*Exercise 24.2.* Suppose $`m>0` and a rational number $`b` satisfies $`ba=1`. Give a formula recovering the original field exactly from the field at depth $`t`, and prove that equal final fields force equal inputs.

*Hint.* Recover the original mean from the final field and undo the retention on the centered component.

*Solution 24.2.* Induct on $`t` to obtain $`b^t a^t=1` by regrouping the product at the next step. By Proposition 24.2 the final mean is the original mean. Subtract it from each final state, multiply by $`b^t` and add the mean back. Theorem 24.3 and the power identity reduce the result to the original state. This reconstructs every vertex, so equal final fields give equal input fields. The inversion is an identity in exact arithmetic and makes no numerical stability claim.

*Lean.* cancelPowers, undoMix, positiveDepthInjective.
-/

theorem cancelPowers (a b : Rat) (h : b*a = 1)
    (t : Nat) : b^t * a^t = 1 := by
  induction t with
  | zero =>
    rw [Rat.pow_zero, Rat.pow_zero, Rat.one_mul]
  | succ t ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    calc
      _ = (b^t * a^t) * (b*a) := by grind
      _ = 1 := by rw [ih, h, Rat.one_mul]

def unmix (s : List V) (b : Rat) (t : Nat)
    (y : V → Rat) : V → Rat :=
  fun v => average s y + b^t * (y v - average s y)

theorem undoMix (s : List V) (a b : Rat)
    (x : V → Rat) (hs : 0 < s.length)
    (h : b*a = 1) (t : Nat) :
    unmix s b t (mixed s a x t) = x := by
  funext v
  unfold unmix
  rw [meanPreserved s a x hs, centeredFormula s a x hs]
  have z := cancelPowers a b h t
  rw [show average s x + a^t * (x v - average s x)
    - average s x = a^t * (x v - average s x) by grind]
  rw [← Rat.mul_assoc, z, Rat.one_mul]
  grind

theorem positiveDepthInjective (s : List V) (a b : Rat)
    (x y : V → Rat) (hs : 0 < s.length)
    (h : b*a = 1) (t : Nat)
    (e : mixed s a x t = mixed s a y t) : x = y := by
  have z := congrArg (unmix s b t) e
  rw [undoMix s a b x hs h, undoMix s a b y hs h] at z
  exact z

end X13.Graph

/-!
# 25. Attention as a weighted read
-/

namespace X13.Reason

/-!
An attention map in a paper is often a square with one bright diagonal. Look instead at a single row for a fixed query. Imagine being given its weights, along with two versions of the value stream, and being asked to sign a guarantee about the change in one output coordinate. The score generator might be proprietary, expensive, or simply unknown. How much of the guarantee can survive without inspecting it?

We work downstream of scoring. Take a finite list $`L` of occurrences, a weight function $`w` and a scalar value function $`v`, both rational. Occurrences can carry position, key, content and any other fields. Use multiple coordinates by making separate choices of $`v`. The abstraction is inspired by the value mixing in \[D-Attention\]. We do not implement an exponential function, rounding, or a particular training procedure.

## The denominator contract

Define the mass $`Z` and the numerator $`N` by

$$`Z(L)=\sum_{i\in L}w_i,\qquad N_v(L)=\sum_{i\in L} w_i v_i.`

Count repetitions. The read is $`A_v=N_v/Z`. Use the convention of total rational division in the program. We require $`Z>0` whenever interpreting this quotient as a normalized output. In particular an all-masked row should be handled by a separate interface rule.

For the next few chapters the occurrence type is arbitrary. A weight or value on an occurrence absent from the list should have no bearing on the hypotheses. This is important for padding, where even the meaning of an absent value may be unspecified.
-/

variable {I : Type}

attribute [local simp] Rat.add_zero Rat.zero_add

def tally (f : I → Rat) : List I → Rat
  | [] => 0
  | i :: t => f i + tally f t

def moment (w v : I → Rat) :=
  tally (fun i => w i * v i)

def attend (w v : I → Rat) (l : List I) :=
  moment w v l / tally w l

theorem restore {z n : Rat} (hz : 0 < z) :
    n / z * z = n := by
  exact Rat.div_mul_cancel (by grind)

theorem restoreRead {w : I → Rat} (v : I → Rat)
    {l : List I} (hz : 0 < tally w l) :
    attend w v l * tally w l = moment w v l :=
  restore hz

/-!
## A one-sided comparison

*Theorem 25.1.* Suppose the row has positive mass and each weight on the list is nonnegative. If $`v_i\le u_i+b` on the list then $`A_v\le A_u+b`. There is no sign restriction on $`b`.

*Proof.* Before normalizing, bound the first numerator by the second plus $`bZ`. For the empty list the sums vanish. At a head occurrence multiply its value inequality by its nonnegative weight and add the tail bound. The mass term for the head and the one for the tail combine by distributivity. For the full list multiply the proposed conclusion by $`Z`, distribute, and cancel the denominators in both reads. This is exactly the numerator bound just proved.

Only the last step uses strict positivity. An induction on normalized rows would have required treating a zero-mass suffix specially. The formal proof keeps the suffix in the unnormalized domain.

*Lean.* restore, restoreRead, shiftedSum, shiftedRead.
-/

theorem shiftedSum (w v u : I → Rat)
    (l : List I) (b : Rat)
    (hw : ∀ i ∈ l, 0 ≤ w i)
    (hv : ∀ i ∈ l, v i ≤ u i + b) :
    moment w v l ≤ moment w u l + b * tally w l := by
  unfold moment
  induction l with
  | nil => simp only [tally]; grind
  | cons i t ih =>
    have h := Rat.mul_le_mul_of_nonneg_left
      (hv i (by simp)) (hw i (by simp))
    have a := ih (fun j hj => hw j (by simp [hj]))
      (fun j hj => hv j (by simp [hj]))
    simp only [tally]
    grind

theorem shiftedRead (w v u : I → Rat)
    (l : List I) (b : Rat)
    (hw : ∀ i ∈ l, 0 ≤ w i)
    (hv : ∀ i ∈ l, v i ≤ u i + b)
    (hz : 0 < tally w l) :
    attend w v l ≤ attend w u l + b := by
  apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.add_mul, restoreRead v hz, restoreRead u hz]
  exact shiftedSum w v u l b hw hv

/-!
## Extremal values

*Proposition 25.2.* A constant value $`c` is reproduced exactly for positive total mass. If in addition weights are nonnegative and values lie in $`[a,b]` on the row, the read lies in that same interval.

*Proof.* Factor $`c` out of the numerator by induction on the list. Both the read and $`c` have the same product with the positive mass. For the interval claim compare the value stream with the two constant streams using Theorem 25.1 with zero shift, reversing the order of comparison for the lower endpoint.

*Lean.* constantMoment, sameProduct, constantRead, readInterval.
-/

theorem constantMoment (w : I → Rat) (c : Rat)
    (l : List I) :
    moment w (fun _ => c) l = c * tally w l := by
  unfold moment
  induction l with
  | nil => simp [tally]
  | cons i l ih => simp only [tally, ih]; grind

theorem sameProduct {x y z : Rat} (hz : 0 < z)
    (h : x * z = y * z) : x = y := by
  apply Rat.le_antisymm
  · exact Rat.le_of_mul_le_mul_right (by grind) hz
  · exact Rat.le_of_mul_le_mul_right (by grind) hz

theorem constantRead (w : I → Rat) (c : Rat)
    (l : List I) (hz : 0 < tally w l) :
    attend w (fun _ => c) l = c := by
  apply sameProduct hz
  rw [restoreRead _ hz, constantMoment]

theorem readInterval (w v : I → Rat) (l : List I)
    (a b : Rat)
    (hw : ∀ i ∈ l, 0 ≤ w i)
    (hv : ∀ i ∈ l, a ≤ v i ∧ v i ≤ b)
    (hz : 0 < tally w l) :
    a ≤ attend w v l ∧ attend w v l ≤ b := by
  have p := shiftedRead w (fun _ => a) v l 0 hw
    (fun i hi => by simpa using (hv i hi).1) hz
  have q := shiftedRead w v (fun _ => b) l 0 hw
    (fun i hi => by simpa using (hv i hi).2) hz
  rw [constantRead w a l hz] at p
  rw [constantRead w b l hz] at q
  exact ⟨by simpa using p, by simpa using q⟩

/-!
## What the query can change

The result concerns a row with fixed weights. If the key and the value are projections of a common hidden state, editing that state can change the weight too. The first question in applying this chapter should be whether the caller freezes the score function. A second is whether the two executions use the same list. Cache eviction, discussed next, violates that premise even when surviving scores stay fixed.

*Figure 25. A signed row.*

Each panel uses the same order for the two entries. The first weight lies below zero. Exercise 25.1 examines the read of this row.

## Exercises

*Exercise 25.1.* Give a row with positive mass and values in the unit interval whose read exceeds one if a negative weight is allowed.

*Hint.* Assign the negative weight to the smaller value.

*Solution 25.1.* Use two Boolean indices with values zero and one. Assign weights $`-1` and $`2` respectively. The total mass is one and the read is two. The proof checks both possible values as well as the row arithmetic.

*Lean.* signedOvershoot.
-/

def bitVal (i : Bool) : Rat := if i then 1 else 0

def signedRow (i : Bool) : Rat := if i then 2 else -1

theorem signedOvershoot :
    (∀ i, 0 ≤ bitVal i ∧ bitVal i ≤ 1) ∧
    tally signedRow [false, true] = 1 ∧
    attend signedRow bitVal [false, true] = 2 := by
  constructor
  · intro i; cases i <;> decide
  · decide +kernel

/-!
*Exercise 25.2.* Can dependence on the shift in Theorem 25.1 be improved uniformly for nonnegative shifts? Show exact attainment for arbitrary rational shift.

*Hint.* Compare a constant with zero.

*Solution 25.2.* Fix any positive-mass row. For the constant streams $`b` and zero, the pointwise difference and the output difference are both $`b` by reproduction. This gives equality even on rows whose weights have no concentration on a single occurrence.

*Lean.* attainedShift.
-/

theorem attainedShift (w : I → Rat) (l : List I)
    (hz : 0 < tally w l) (b : Rat) :
    attend w (fun _ => b) l =
      attend w (fun _ => 0) l + b := by
  rw [constantRead w b l hz, constantRead w 0 l hz]
  simp

/-!
# 26. Streaming and discarding context

An implementation team proposes two changes to a long-context model. First, process a query through blocks of keys and values, merging small summaries. Second, forget blocks that receive little weight. The requests for mathematical review are different. For the first, ask which quantity is preserved at each merge. For the second, insist on a unit of loss. Does little weight mean few tokens, low maximum score, or a small fraction of the normalizer?

Read \[D-Memory\] and \[D-Flash\] for the systems motivation and \[D-Cache\] for an example of cache management. Here we fix one query throughout. No assertion about execution time, exponent range or the next query will enter the certificate.

## Sufficient information for a merge

For a block $`B` store the pair $`(Z(B),N_v(B))`. Merge two pairs by componentwise addition. This choice lets an empty block have a perfectly useful summary. Normalization is delayed until a caller requests an output.
-/

def summary (w v : I → Rat) (l : List I) :=
  (tally w l, moment w v l)

def mergeRows (x y : Rat × Rat) :=
  (x.1 + y.1, x.2 + y.2)

def stream (w v : I → Rat) :
    List (List I) → Rat × Rat
  | [] => (0, 0)
  | l :: ls =>
    mergeRows (summary w v l) (stream w v ls)

/-!
*Theorem 26.1.* For every finite list of blocks the streamed summary equals the summary of the concatenated list. No positivity or nonemptiness is required.

*Proof.* For an arbitrary summand the tally of a concatenation splits at the boundary. Induct on the first list, reassociating the head addition. Apply this fact once to weights and once to weighted values. An induction on the list of blocks now removes the first block, substitutes the induction hypothesis for the rest, and applies the two-block equality backwards. The empty case has two zero entries on both sides.

*Lean.* tallyAppend, summaryAppend, exactStream.
-/

theorem tallyAppend (f : I → Rat) (l r : List I) :
    tally f (l ++ r) = tally f l + tally f r := by
  induction l with
  | nil => simp [tally]
  | cons i t ih =>
    simp only [List.cons_append, tally, ih]
    grind

theorem summaryAppend (w v : I → Rat) (l r : List I) :
    summary w v (l ++ r) =
      mergeRows (summary w v l) (summary w v r) := by
  simp only [summary, mergeRows, moment, tallyAppend]

theorem exactStream (w v : I → Rat)
    (blocks : List (List I)) :
    stream w v blocks = summary w v blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons l ls ih =>
    rw [stream, ih, List.flatten_cons, summaryAppend]

/-!
## Price of a missing block

Write $`K` for the retained block, $`D` for the discarded one and $`L=K` followed by $`D`. We use $`z_K,z_D,z_L` for their masses and $`a_K,a_L` for the two reads we intend to compare. Fixing an order in this formula is convenient. The next chapter will examine reordering.

*Lemma 26.2.* If $`z_K,z_L>0`, then

$$`(a_L-a_K)z_L=N_v(D)-a_K z_D.`

*Proof.* Expand the left side and cancel the first denominator. Split the full numerator and mass at the block boundary. The retained numerator cancels against $`a_K z_K`. No normalized read of the discarded block appears.

*Lean.* residualMass.
-/

theorem residualMass (w v : I → Rat) (k d : List I)
    (hk : 0 < tally w k)
    (hl : 0 < tally w (k ++ d)) :
    (attend w v (k ++ d) - attend w v k) *
      tally w (k ++ d) =
      moment w v d - attend w v k * tally w d := by
  have a := restoreRead v hl
  have b := restoreRead v hk
  have c : moment w v (k ++ d) =
      moment w v k + moment w v d := tallyAppend _ k d
  rw [tallyAppend] at a ⊢
  grind

/-!
*Theorem 26.3.* Under the same mass conditions suppose $`w_i\ge0` for discarded occurrences. If $`a_K-b\le v_i\le a_K+b` there, then with $`e=(a_L-a_K)z_L`,

$$`-b z_D\le e\le b z_D.`

Thus an error budget $`\epsilon` for the normalized read can be tested in mass units by comparing $`b z_D` with $`\epsilon z_L`.

*Proof.* Compare the discarded numerator from below and above with the numerators for the two constant endpoints. Use the unnormalized comparison of Chapter 25 with shift zero. Factor the constants out of their sums, subtract $`a_K z_D` and apply the residual identity. If the budget test succeeds, multiply each desired bound on $`a_L-a_K` by the positive full mass and apply the two inequalities.

*Lean.* tailBound, budgetRead.
-/

theorem tailBound (w v : I → Rat) (k d : List I)
    (hk : 0 < tally w k)
    (hl : 0 < tally w (k ++ d)) (b : Rat)
    (hw : ∀ i ∈ d, 0 ≤ w i)
    (hv : ∀ i ∈ d, attend w v k - b ≤ v i ∧
      v i ≤ attend w v k + b) :
    let e := (attend w v (k ++ d) - attend w v k) *
      tally w (k ++ d)
    (-b) * tally w d ≤ e ∧ e ≤ b * tally w d := by
  dsimp only
  rw [residualMass w v k d hk hl]
  have p := shiftedSum w (fun _ => attend w v k - b)
    v d 0 hw (fun i hi => by simpa using (hv i hi).1)
  have q := shiftedSum w v (fun _ => attend w v k + b)
    d 0 hw (fun i hi => by simpa using (hv i hi).2)
  rw [constantMoment] at p q
  grind

theorem budgetRead (w v : I → Rat) (k d : List I)
    (hk : 0 < tally w k)
    (hl : 0 < tally w (k ++ d)) (b eps : Rat)
    (hw : ∀ i ∈ d, 0 ≤ w i)
    (hv : ∀ i ∈ d, attend w v k - b ≤ v i ∧
      v i ≤ attend w v k + b)
    (cost : b * tally w d ≤ eps * tally w (k ++ d)) :
    let delta := attend w v (k ++ d) - attend w v k
    (-eps) ≤ delta ∧ delta ≤ eps := by
  obtain ⟨p,q⟩ := tailBound w v k d hk hl b hw hv
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hl
  · exact Rat.le_trans (by grind) p
  · exact Rat.le_trans q cost

/-!
One practical use is to audit a proposed deletion on stored traces. The premise involving $`v_i` asks about information a deletion algorithm may be about to destroy. Evaluate it before deletion, or supply a retained bound for it. Reusing a certificate after changing the query would require a separate argument about the new weights. Choosing blocks adaptively is compatible with checking the final inequalities on that row.

*Figure 26. Keep the denominator.*

Arrows carry pairs until the merge. Compare the full read with the result of normalizing the kept block alone. Only the former uses the omitted mass.

## Exercises

*Exercise 26.1.* Suppose every discarded value equals $`a_K+b`. Can the upper error in Theorem 26.3 be attained?

*Hint.* Start with the residual identity and use equality in the numerator.

*Solution 26.1.* Induct over the discarded list to replace each summand by its constant-value counterpart. Its numerator is $`(a_K+b)z_D`. Subtracting the retained contribution gives exactly $`b z_D`.

*Lean.* constantOn, tightTail.
-/

theorem constantOn (w v : I → Rat) (d : List I)
    (c : Rat) (h : ∀ i ∈ d, v i = c) :
    moment w v d = c * tally w d := by
  unfold moment
  induction d with
  | nil => simp [tally]
  | cons i t ih =>
    have a := ih (fun j hj => h j (by simp [hj]))
    simp only [tally, a, h i (by simp)]
    grind

theorem tightTail (w v : I → Rat) (k d : List I)
    (hk : 0 < tally w k)
    (hl : 0 < tally w (k ++ d)) (b : Rat)
    (h : ∀ i ∈ d, v i = attend w v k + b) :
    (attend w v (k ++ d) - attend w v k) *
      tally w (k ++ d) = b * tally w d := by
  rw [residualMass w v k d hk hl, constantOn w v d _ h]
  grind

/-!
*Exercise 26.2.* Exhibit two pairs of blocks with the same individual block reads in order and different combined reads.

*Hint.* Repeat a value within one of the two blocks.

*Solution 26.2.* Use unit weights. The blocks containing zero alone and one alone read zero and one. Duplicate the zero and keep the one. The two pairs give combined reads $`1/2` and $`1/3`. A protocol receiving only the block reads would receive the same input in these two cases.

*Lean.* lostNormalizer.
-/

def plainRead := attend (fun _ => 1) bitVal

theorem lostNormalizer :
    plainRead [false] = 0 ∧
    plainRead [false,false] = 0 ∧
    plainRead [true] = 1 ∧
    plainRead [false,true] = 1 / 2 ∧
    plainRead [false,false,true] = 1 / 3 ∧
    plainRead [false,true] ≠
      plainRead [false,false,true] := by
  decide +kernel

/-!
# 27. What a memory can retrieve

A prompt contains a sequence of key and bit pairs. A final key asks for its bit. Before measuring accuracy, settle the policy on conflicting entries. A dataset that asks for the latest assignment is testing something different from a dataset that asks for the prevailing assignment. See \[D-Position\] for position-sensitive retrieval experiments and \[D-Recall\] for work comparing memory architectures. Here the rival policies will be separated by exact finite witnesses.

## Mass on the two answers

For a row of nonnegative weights with positive mass, label the occurrences by a Boolean function $`y`. Let $`s` be the total weight on true entries and $`t` the total on false entries. Use strict majority for the true answer. We will explicitly see what happens on a tie. The definition below masks the weights themselves, so there is no need to compact the list after matching.
-/

def votes (w : I → Rat) (y : I → Bool) (b : Bool) :=
  tally (fun i => if y i = b then w i else 0)

def score (w : I → Rat) (y : I → Bool) :=
  attend w (fun i => bitVal (y i))

/-!
*Theorem 27.1.* For positive total mass, the numerator for the bit stream is $`s`, the mass is $`s+t` and the read $`p` satisfies

$$`(2p-1)Z=s-t,\qquad p>1/2\ \Longleftrightarrow\ s>t.`

*Proof.* The first two identities follow by induction over entries. At a true entry add its weight to the numerator and the true tally. At a false one add it to the false tally alone. Substitute into $`2pZ-Z` after canceling $`Z` in the normalized term. To recover the decision, compare $`pZ` with $`(1/2)Z` by positivity of $`Z`. The latter is half the sum of the two tallies.

*Lean.* voteSplit, bitNumerator, signedGap, majority.
-/

theorem voteSplit (w : I → Rat) (y : I → Bool)
    (l : List I) :
    tally w l = votes w y true l + votes w y false l := by
  unfold votes
  induction l with
  | nil => simp [tally]
  | cons i t ih =>
    cases h : y i <;> simp only [tally, h] <;> grind

theorem bitNumerator (w : I → Rat) (y : I → Bool)
    (l : List I) :
    moment w (fun i => bitVal (y i)) l =
      votes w y true l := by
  unfold votes moment
  induction l with
  | nil => rfl
  | cons i t ih =>
    cases h : y i <;>
      simp [tally, bitVal, h, ih] at *

theorem signedGap (w : I → Rat) (y : I → Bool)
    (l : List I) (hz : 0 < tally w l) :
    (2 * score w y l - 1) * tally w l =
      votes w y true l - votes w y false l := by
  have h := restoreRead (fun i => bitVal (y i)) hz
  rw [bitNumerator] at h
  have a := voteSplit w y l
  unfold score
  grind

theorem majority (w : I → Rat) (y : I → Bool)
    (l : List I) (hz : 0 < tally w l) :
    1 / 2 < score w y l ↔
      votes w y false l < votes w y true l := by
  have h := restoreRead (fun i => bitVal (y i)) hz
  rw [bitNumerator] at h
  have a := voteSplit w y l
  have half : (1 / 2 : Rat) * 2 = 1 := by decide +kernel
  unfold score
  constructor
  · intro u
    have g := Rat.mul_lt_mul_of_pos_right u hz
    grind
  · intro u
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hz)
    grind

/-!
## Exchangeability without positions

*Theorem 27.2.* If the occurrences are permuted with their fields intact, every read with fixed weight and value functions is unchanged.

*Proof.* Prove the stronger assertion for an arbitrary tally. The empty permutation is immediate. Prepending the same head adds equal terms, an adjacent swap exchanges two summands, and concatenating proofs of permutation composes equalities. Apply the resulting lemma to each of the two sums defining the read.

*Lean.* tallyPerm, readPerm.
-/

theorem tallyPerm (f : I → Rat) {l r : List I}
    (h : l.Perm r) : tally f l = tally f r := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [tally, ih]
  | swap => simp only [tally]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem readPerm (w v : I → Rat) {l r : List I}
    (h : l.Perm r) :
    attend w v l = attend w v r := by
  unfold attend moment
  rw [tallyPerm w h, tallyPerm (fun i => w i * v i) h]

/-!
An occurrence that carries an absolute position retains it in this operation. Exchanging two sentences and then assigning their new positions is a different experiment. One can use this distinction in a diagnostic. Shuffle physical storage maintaining logical indices in one trial, then reassign logical indices in a second trial. A change in the first trial challenges the assumed row computation. A change only in the second invites an investigation into positional information.

## Exact matching

Use a natural number key and a rational value. An exact-match row gives weight one to the requested key and zero to all others. The next result isolates the condition on a clean memory. It leaves a miss to the caller, under the positive-mass contract.
-/

def matchKey (q : Nat) (i : Nat × Rat) : Rat :=
  if i.1 = q then 1 else 0

/-!
*Proposition 27.3.* If all matches to $`q` store $`c` and the match mass is positive, exact-match attention returns $`c`, regardless of the contents of other entries.

*Proof.* In the numerator, replace a matching entry by $`c` using the premise. A nonmatching entry has weight zero, so the same replacement preserves its contribution. Induct on the list to obtain $`N=cZ` and cancel the positive mass.

*Lean.* matchMoment, matchRecall.
-/

theorem matchMoment (q : Nat) (c : Rat)
    (l : List (Nat × Rat))
    (h : ∀ i ∈ l, i.1 = q → i.2 = c) :
    moment (matchKey q) Prod.snd l =
      c * tally (matchKey q) l := by
  unfold moment
  induction l with
  | nil => simp [tally]
  | cons i t ih =>
    have a := ih (fun j hj => h j (by simp [hj]))
    have b : matchKey q i * i.2 = c * matchKey q i := by
      by_cases e : i.1 = q
      · rw [h i (by simp) e]; grind
      · simp [matchKey, e]
    simp only [tally, a, b]
    grind

theorem matchRecall (q : Nat) (c : Rat) (l : List (Nat × Rat))
    (h : ∀ i ∈ l, i.1 = q → i.2 = c)
    (hz : 0 < tally (matchKey q) l) :
    attend (matchKey q) Prod.snd l = c := by
  apply sameProduct hz
  rw [restoreRead Prod.snd hz, matchMoment q c l h]

/-!
*Figure 27. Two orders with a common read.*

The drawings use unit weights. The requested last label changes when storage order reverses. The scalar supplied to the decoder stays fixed.

## Exercises

*Exercise 27.1.* Suppose a deterministic decoder sees only the scalar read. Can it always return the last bit in two conflicting assignments to one key, with arbitrary fixed weights on the two bit values?

*Hint.* Reverse the list and apply Theorem 27.2.

*Solution 27.1.* On the lists zero then one, and one then zero, the reads coincide. The first answer would have to be true and the second false. Applying the same decoder gives a contradiction. The result even permits a decoder with a hand-designed tie policy.

*Lean.* noLast.
-/

theorem noLast (w : Bool → Rat) (decode : Rat → Bool) :
    ¬ (decode (attend w bitVal [false,true]) = true ∧
       decode (attend w bitVal [true,false]) = false) := by
  have h : [false,true].Perm [true,false] :=
    List.Perm.swap _ _ _
  rw [readPerm w bitVal h]
  grind

/-!
*Exercise 27.2.* Construct two assignments to key seven whose read is precisely at the decision boundary, even with an unrelated entry of value one hundred between them.

*Hint.* One unit of weight should vote each way.

*Solution 27.2.* Store zero and one under seven and the outlier under eight. There are two units of mass, the numerator is one and the normalized answer is one half. A strict test of the kind above returns false.

*Lean.* tiedRecall.
-/

theorem tiedRecall :
    let l : List (Nat × Rat) := [(7,0),(8,100),(7,1)]
    tally (matchKey 7) l = 2 ∧
    moment (matchKey 7) Prod.snd l = 1 ∧
    attend (matchKey 7) Prod.snd l = 1 / 2 ∧
    ¬ (1 / 2 < attend (matchKey 7) Prod.snd l) := by
  decide +kernel

/-!
# 28. A gradient step inside a prompt

A model is given examples followed by a query. There are two popular descriptions of what happens next. In one the query matches examples and combines their values. In the other the examples train a predictor which is evaluated on the query. Can the two descriptions specify the same rational function for every prompt?

We build an instance inspired by the weight construction in \[D-Context\]. The example is small enough to audit at three levels. We identify a gradient through a polynomial identity, exhibit a read computing the update, and show what repeated residual reads would have to recompute. No claim about the mechanism learned by an arbitrary trained model follows from this construction.

## The coefficient of a perturbation

Fix scalar inputs $`x_i`, labels $`y_i` and an initial slope $`a`. Store inputs and labels as functions of the occurrence. Set $`r_i(a)=a x_i-y_i` and define

$$`L(a)=\sum_i r_i(a)^2,\qquad G(a)=\sum_i x_i r_i(a),\qquad H=\sum_i x_i^2.`

We call $`G` the gradient of half the squared loss in the following algebraic sense. The linear term of the increment of the full loss is $`2hG`. This definition avoids invoking a differential calculus on the machine representation.
-/

def err (x y : I → Rat) (a : Rat) (i : I) :=
  a * x i - y i

def loss (x y : I → Rat) (a : Rat) :=
  moment (err x y a) (err x y a)

def grad (x y : I → Rat) (a : Rat) :=
  moment x (err x y a)

/-!
*Theorem 28.1.* For every rational increment $`h`,

$$`L(a+h)=L(a)+2hG(a)+h^2H,\qquad G(a+h)=G(a)+hH.`

*Proof.* The head residual changes by $`h x_i`. Squaring produces a cross term $`2h x_i r_i(a)` and a quadratic term $`h^2 x_i^2`. Multiplication by the input instead produces the gradient increment $`h x_i^2`. Induct over the prompt to collect both contributions. All sums over the empty prompt vanish.

*Lean.* variation, gradShift.
-/

theorem variation (x y : I → Rat) (a h : Rat)
    (l : List I) :
    loss x y (a+h) l = loss x y a l +
      2*h*grad x y a l + h*h*moment x x l := by
  unfold loss grad moment err
  induction l with
  | nil => simp only [tally]; grind
  | cons i t ih =>
    simp only [tally]
    grind

theorem gradShift (x y : I → Rat) (a h : Rat)
    (l : List I) :
    grad x y (a+h) l =
      grad x y a l + h*moment x x l := by
  unfold grad moment err
  induction l with
  | nil => simp only [tally]; grind
  | cons i t ih =>
    simp only [tally]
    grind

/-!
## A linear attention head

Give the query $`q` the key interaction $`q x_i` and store the residual as value. This is a signed, unnormalized linear head. Mix its sum into the skip prediction $`aq` with coefficient $`-\eta`. To keep the data flow visible the Lean definition of the head uses the numerator primitive directly.
-/

def headStep (x y : I → Rat) (a eta q : Rat)
    (l : List I) :=
  a*q - eta*moment (fun i => q*x i) (err x y a) l

def fitStep (x y : I → Rat) (a eta : Rat)
    (l : List I) :=
  a - eta*grad x y a l

/-!
*Theorem 28.2.* The output of the head with its skip prediction agrees at every query with the predictor of slope $`a-\eta G(a)`.

*Proof.* Pull $`q` out of the sum one entry at a time by distributivity. The remaining sum is $`G(a)`. Factor the common $`q` out of the skip prediction and the correction. The same updated slope works simultaneously for every query.

*Lean.* queryFactor, oneStep.
-/

theorem queryFactor (x v : I → Rat) (q : Rat) (l : List I) :
    moment (fun i => q*x i) v l = q * moment x v l := by
  unfold moment
  induction l with
  | nil => simp [tally]
  | cons i t ih => simp only [tally, ih]; grind

theorem oneStep (x y : I → Rat) (a eta q : Rat)
    (l : List I) :
    headStep x y a eta q l = fitStep x y a eta l * q := by
  unfold headStep fitStep grad
  rw [queryFactor]
  grind

/-!
## Updating the values

A second layer might use the original residuals or refresh them from predictions at the examples. Define recursion on depth. At depth zero use $`a q`. At the next depth compute a skip prediction and residuals with the previous function and perform the signed read. A second recursion updates just the scalar slope by gradient descent. Both use the same examples at all depths. The read can see every example. This matters in a causal architecture where hidden states of early tokens may lack information from later demonstrations.
-/

def stack (x y : I → Rat) (l : List I)
    (a eta : Rat) : Nat → Rat → Rat
  | 0 => fun q => a*q
  | n+1 => fun q =>
    let p := stack x y l a eta n
    p q - eta*moment (fun i => q*x i)
      (fun i => p (x i) - y i) l

def train (x y : I → Rat) (l : List I)
    (a eta : Rat) : Nat → Rat
  | 0 => a
  | n+1 => fitStep x y (train x y l a eta n) eta l

/-!
*Theorem 28.3.* At each finite depth, the recursive read agrees as a function with prediction from the recursively trained slope.

*Proof.* At depth zero the two functions agree by definition. Substitute the induction hypothesis as a function equality. This replaces both the skip prediction and every prediction used to form a residual. The resulting expression is precisely the one-layer construction at the current slope. Apply Theorem 28.2.

*Lean.* stackedFit.
-/

theorem stackedFit (x y : I → Rat) (l : List I)
    (a eta : Rat) (n : Nat) :
    stack x y l a eta n =
      fun q => train x y l a eta n * q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext q
    rw [stack, ih, train]
    exact oneStep x y (train x y l a eta n) eta q l

/-!
*Figure 28. What enters the second layer.*

The horizontal axis counts steps, the vertical axis gives the prediction at one. Exercise 28.2 evaluates the two possible second steps on a single example.

## Exercises

*Exercise 28.1.* Suppose $`\eta H=1`. Show that the new gradient vanishes in a single step. Do not assume that the labels come from a linear teacher.

*Hint.* Use the second identity in Theorem 28.1.

*Solution 28.1.* The increment is $`-\eta G(a)`. The new gradient is $`G(a)-G(a)(\eta H)`, which vanishes by the hypothesis. This concerns the aggregate gradient. Individual residuals were never set to zero.

*Lean.* oneShot.
-/

theorem oneShot (x y : I → Rat) (l : List I)
    (a eta : Rat) (h : eta*moment x x l = 1) :
    grad x y (fitStep x y a eta l) l = 0 := by
  have s : fitStep x y a eta l =
      a + -(eta*grad x y a l) := by unfold fitStep; grind
  rw [s, gradShift]
  grind

/-!
*Exercise 28.2.* Test the danger of reusing the first residual on a second pass. Use one example $`(1,1)`, initial slope zero, unit step and query one.

*Hint.* Compare the refreshed two-step predictor with adding the first correction twice.

*Solution 28.2.* The first correction is one. Reusing it twice gives two. With refresh, the example is already fitted after one pass, so the second output stays at one. The calculation below evaluates both the one-pass and recursive functions.

*Lean.* staleValue.
-/

theorem staleValue :
    let x : Unit → Rat := fun _ => 1
    let d := headStep x x 0 1 1 [()]
    d = 1 ∧ d + d = 2 ∧
      stack x x [()] 0 1 2 1 = 1 := by
  decide +kernel

/-!
# 29. Can an untrusted model prove a theorem?

A search model proposes a useful premise. A second model ranks the steps that could follow. A third estimates whether a completed argument is convincing. These tasks can be studied experimentally, as in work on premise retrieval \[D-Dojo\] and process supervision \[D-Process\]. For mathematical reliability we ask an additional question. Exactly what would a verifier have to check if all three models were adversarial?

We construct a small proof language for this question. Its syntax is deliberately less expressive than the Lean language in which we verify it. This separation lets us quantify over malformed candidate arguments inside ordinary theorems. A weight, likelihood or reward attached to a tree is free to be wildly inaccurate. The checker must still recognize which uses of the rule book are legal.

## A rule book and a certificate

Atoms are natural numbers. A database consists of a list of facts and a list of triples $`(a,b,c)` meaning that from $`a` and $`b` we may infer $`c`. Reusing the same premise is legal. A tree is either a leaf claiming a fact or a fork claiming a conclusion above two child arguments. Every tree has a root, whether justified or not. The checker asks for exact membership of a fact or of the ordered rule instance. At a fork it must also accept both subtrees.
-/

structure Rule where
  left : Nat
  right : Nat
  target : Nat
  deriving DecidableEq

structure Base where
  facts : List Nat
  rules : List Rule

inductive Tree where
  | leaf (atom : Nat)
  | fork (claim : Nat) (left right : Tree)

def root : Tree → Nat
  | .leaf a => a
  | .fork c _ _ => c

def checks (d : Base) : Tree → Bool
  | .leaf a => decide (a ∈ d.facts)
  | .fork c p q =>
    checks d p && checks d q &&
      decide (Rule.mk (root p) (root q) c ∈ d.rules)

def accepts (d : Base) (goal : Nat) (p : Tree) :=
  checks d p && decide (root p = goal)

/-!
## The meaning of acceptance

An interpretation is a predicate $`M` on the atoms. It models the database when it contains every fact and is closed under every listed triple. Say that $`d` entails $`g` if every model of $`d` contains $`g`. Notice how different the two tests look. The checker examines a finite object, while the definition of entailment quantifies over arbitrary predicates.
-/

structure Models (d : Base) (m : Nat → Prop) : Prop where
  fact : ∀ a ∈ d.facts, m a
  step : ∀ r ∈ d.rules, m r.left → m r.right → m r.target

def Entails (d : Base) (g : Nat) :=
  ∀ m, Models d m → m g

/-!
*Theorem 29.1.* For every database, goal and candidate, acceptance implies entailment of the requested goal.

*Proof.* First show that the root of any checked tree belongs to an arbitrary model. At a leaf apply the fact clause. At a fork extract the two successful checks and the membership of the triple. By induction both child roots are true in the model. Its closure clause gives the claimed conclusion. Finally the goal check identifies this conclusion with the requested atom.

*Lean.* checkedRoot, sound.
-/

theorem checkedRoot {d : Base} {m : Nat → Prop}
    (hm : Models d m) (p : Tree)
    (h : checks d p = true) : m (root p) := by
  induction p with
  | leaf a =>
    simp only [checks, decide_eq_true_eq] at h
    exact hm.fact a h
  | fork c p q ih jh =>
    simp only [checks, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact hm.step _ h.2 (ih h.1.1) (jh h.1.2)

theorem sound {d : Base} {g : Nat} {p : Tree}
    (h : accepts d g p = true) : Entails d g := by
  simp only [accepts, Bool.and_eq_true,
    decide_eq_true_eq] at h
  intro m hm
  rw [← h.2]
  exact checkedRoot hm p h.1

/-!
## Is the certificate language complete?

Soundness alone admits a useless checker that rejects every tree. To go in the opposite direction build a particular interpretation from the checker itself. Put an atom in $`P` precisely when some tree is accepted for it. The crucial property to verify is closure under actual rules.
-/

def Provable (d : Base) (g : Nat) :=
  ∃ p, accepts d g p = true

/-!
*Theorem 29.2.* An atom is entailed exactly when there is an accepted finite tree for it.

*Proof.* The interpretation $`P` is a model. For any fact choose its leaf. For a rule and two witnesses, make a fork with those witnesses as children and the rule target at the root. Their previous goal checks ensure that their roots are exactly the two premises of the rule. Hence the fork is accepted. Now specialize entailment to $`P` to get a witness. Conversely any witness establishes entailment by Theorem 29.1.

*Lean.* treeModel, certificateIff.
-/

theorem treeModel (d : Base) : Models d (Provable d) := by
  constructor
  · intro a ha
    exact ⟨.leaf a, by simp [accepts, root, checks, ha]⟩
  · intro r hr hp hq
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    simp only [accepts, Bool.and_eq_true,
      decide_eq_true_eq] at hp hq
    refine ⟨.fork r.target p q, ?_⟩
    rw [accepts, checks, root, hp.1, hq.1, hp.2, hq.2]
    simp [hr]

theorem certificateIff (d : Base) (g : Nat) :
    Entails d g ↔ Provable d g := by
  constructor
  · intro h
    exact h _ (treeModel d)
  · rintro ⟨p,hp⟩
    exact sound hp

/-!
The result guarantees existence. It says nothing about whether a particular sampler will ever suggest the right tree. There is also a boundary on what the check certifies. A mistakenly entered fact is available to every proof, and a faithful theorem about the wrong goal is still a mistake in formalization. In an experimental report record who fixed the database and the goal before discussing the quality of the generator.

*Figure 29. The final rule is legal on both sides.*

The facts on the right omit one. An audit that reads only the two child labels and the final conclusion misses the broken leaf. See Exercise 29.1 and Exercise 30.2.

## Exercises

*Exercise 29.1.* Show that it is insufficient to check just the last rule. Use one genuine premise and another which has no support. Also refute the conclusion semantically.

*Hint.* Use a predicate true only at the genuine premise.

*Solution 29.1.* Take fact zero and the single rule from zero and one to two. The last triple is legal but a leaf claiming one fails. The interpretation containing only zero is closed because the second premise is false. It omits two.

*Lean.* badBookWitness.
-/

def tiny : Base := ⟨[0], [⟨0,1,2⟩]⟩

theorem badBookWitness :
    Rule.mk 0 1 2 ∈ tiny.rules ∧
    accepts tiny 2 (.fork 2 (.leaf 0) (.leaf 1)) =
      false ∧ ¬ Entails tiny 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have m : Models tiny (fun i => i = 0) := by
    constructor
    · simp [tiny]
    · simp [tiny]
  exact Nat.noConfusion (h (fun i => i = 0) m)

/-!
*Exercise 29.2.* Given a checked tree for a different goal, prove that it cannot pass the final acceptance test for the requested goal.

*Hint.* Isolate the root comparison.

*Solution 29.2.* The root test is false when the roots differ. The conjunction therefore fails even without using the internal check. We state the stronger result with no assumption about the quality of the tree.

*Lean.* wrongGoal.
-/

theorem wrongGoal (d : Base) (g : Nat) (p : Tree)
    (h : root p ≠ g) : accepts d g p = false := by
  simp [accepts, h]

/-!
# 30. Search depth and lost premises

How should a retrieval system be evaluated when a proof may require several steps? A high score on the final inference is of little use if one of its premises has been removed. A proof appearing in one search run says little about what a smaller budget can find. We can separate those issues by defining an exhaustive baseline with a transparent budget.

## A bounded prover

At budget zero, return whether the goal is a listed fact. With one more unit of budget, still allow the fact test. Also scan all rules for a rule concluding the goal whose two premises are both found at the previous budget. A call on one premise does not spend the budget of the other. We are measuring maximum depth along a branch. Search width and total work are intentionally left unbounded by this parameter.

This is a Boolean prover. It returns no proof text. The next theorem constructs a mathematical witness of acceptance whenever it returns true. In implementing an external search service one might instead transmit the actual tree to a separate checker.
-/

def finds (d : Base) : Nat → Nat → Bool
  | 0, g => decide (g ∈ d.facts)
  | n+1, g =>
    decide (g ∈ d.facts) || d.rules.any (fun r =>
      decide (r.target = g) && finds d n r.left &&
        finds d n r.right)

def height : Tree → Nat
  | .leaf _ => 0
  | .fork _ p q => max (height p) (height q) + 1

/-!
*Lemma 30.1.* If the search succeeds at budget $`n`, an accepted tree exists of height at most $`n`.

*Proof.* Induct on the budget, keeping the goal general. Fact successes give a leaf. In the remaining case the successful scan provides a specific rule and two successful smaller calls. Apply induction to each one. Form a fork, using the goal checks of the two witnesses to match the ordered premises. The maximum child height is at most the previous budget. One more level fits.

*Lean.* foundTree.
-/

theorem foundTree (d : Base) (n g : Nat)
    (h : finds d n g = true) :
    ∃ p, accepts d g p = true ∧ height p ≤ n := by
  induction n generalizing g with
  | zero =>
    simp only [finds, decide_eq_true_eq] at h
    exact ⟨.leaf g, by simp [accepts, checks, root, h],
      Nat.le_refl _⟩
  | succ n ih =>
    simp only [finds, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨r,hr,⟨⟨e,a⟩,b⟩⟩
    · exact ⟨.leaf g, by simp [accepts, checks, root, h],
        Nat.zero_le _⟩
    obtain ⟨p,hp,lp⟩ := ih _ a
    obtain ⟨q,hq,lq⟩ := ih _ b
    simp only [accepts, Bool.and_eq_true,
      decide_eq_true_eq] at hp hq
    refine ⟨.fork r.target p q, ?_, ?_⟩
    · rw [accepts, checks, root, hp.1, hq.1, hp.2, hq.2]
      subst g
      simp [hr]
    · rw [height]; omega

/-!
## The converse

*Lemma 30.2.* A checked tree is found at its root for every budget at least its height.

*Proof.* Induct on the tree. At a leaf the fact disjunct works for any budget. A fork needs a positive budget. Subtract one and apply the induction hypotheses to both children, whose heights are bounded by the new budget. The very rule used by the successful check witnesses a successful scan. No assumption on rule order is needed.

*Lean.* treeFound.
-/

theorem treeFound {d : Base} (p : Tree) (n : Nat)
    (hp : checks d p = true) (hn : height p ≤ n) :
    finds d n (root p) = true := by
  induction p generalizing n with
  | leaf a =>
    simp only [checks, decide_eq_true_eq] at hp
    cases n <;> simp [finds, root, hp]
  | fork c p q ih jh =>
    simp only [checks, Bool.and_eq_true,
      decide_eq_true_eq] at hp
    rw [height] at hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [finds, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨_, hp.2,
        ⟨rfl, ih n hp.1.1 (by omega)⟩,
        jh n hp.1.2 (by omega)⟩

/-!
*Theorem 30.3.* Entailment is equivalent to success at some finite budget.

*Proof.* By Theorem 29.2, entailment supplies an accepted tree. Search with its height as budget. Lemma 30.2 gives success, and acceptance identifies the root with the goal. Conversely extract a tree from a successful search by Lemma 30.1 and invoke soundness.

*Lean.* eventual.
-/

theorem eventual (d : Base) (g : Nat) :
    Entails d g ↔ ∃ n, finds d n g = true := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (certificateIff d g).mp h
    simp only [accepts, Bool.and_eq_true,
      decide_eq_true_eq] at hp
    rw [← hp.2]
    exact ⟨height p, treeFound p _ hp.1 (Nat.le_refl _)⟩
  · rintro ⟨n,h⟩
    obtain ⟨p,hp,_⟩ := foundTree d n g h
    exact sound hp

/-!
## Retrieval as a change of theory

Suppose the ranker selects a subdatabase for the duration of a run. This convention excludes hallucinated rules. A generated intermediate rule would require its own justification before admission.

*Proposition 30.4.* If every selected fact and rule belongs to the original database, bounded success on the selection implies entailment in the original database.

*Proof.* Every model of the original database is a model of the selection by the two inclusions. Use Theorem 30.3 to obtain entailment for the selection, then specialize it to that model. The score function need not be specified.

*Lean.* subsearch.
-/

theorem subsearch (s d : Base) (n g : Nat)
    (hf : ∀ a ∈ s.facts, a ∈ d.facts)
    (hr : ∀ r ∈ s.rules, r ∈ d.rules)
    (h : finds s n g = true) : Entails d g := by
  intro m hm
  apply (eventual s g).mpr ⟨n,h⟩ m
  exact ⟨fun a ha => hm.fact a (hf a ha),
    fun r hR => hm.step r (hr r hR)⟩

/-!
## Exercises

*Exercise 30.1.* Prove budget monotonicity for a fixed database.

*Hint.* Use the tree as a common witness across budgets.

*Solution 30.1.* Extract a tree of height at most the smaller budget and extend the height inequality by transitivity. Its root is the requested goal. Apply Lemma 30.2 at the larger budget. The proof does not need to compare two search traces.

*Lean.* moreDepth.
-/

theorem moreDepth (d : Base) (n k g : Nat)
    (h : finds d n g = true) (e : n ≤ k) :
    finds d k g = true := by
  obtain ⟨p,hp,lp⟩ := foundTree d n g h
  simp only [accepts, Bool.and_eq_true,
    decide_eq_true_eq] at hp
  rw [← hp.2]
  exact treeFound p k hp.1 (Nat.le_trans lp e)

/-!
*Exercise 30.2.* A ranker keeps the only rule but drops one of two facts. Exhibit a case where no increase in search depth repairs the damage.

*Hint.* Revisit the countermodel in Exercise 29.1.

*Solution 30.2.* Give the full database facts zero and one, with their joint conclusion two. A depth-one search succeeds. Retain just zero and the rule, obtaining the earlier database. Success at any depth would imply entailment, contrary to the checked countermodel.

*Lean.* lostPremise.
-/

theorem lostPremise :
    finds ⟨[0,1], tiny.rules⟩ 1 2 = true ∧
    ∀ n, finds tiny n 2 ≠ true := by
  refine ⟨by decide, ?_⟩
  intro n h
  exact badBookWitness.2.2 ((eventual tiny 2).mpr ⟨n,h⟩)

/-!
# 31. Learning from rejection

Return a single bit after every attempt and a search engine might try the same broken argument all afternoon. Return a counterexample and it can test thousands of proposals against the same obstruction. The savings depend on how much the candidates have in common. This chapter studies the worst-case guarantee when a failed proposal comes with a test that it fails.

The setting draws on counterexample-guided synthesis \[D-Synthesis\]. Think of candidate programs paired with a finite list of obligations, or of candidate invariants paired with checks on a finite transition system. The list of tests defines the specification in this chapter. Passing a public test suite is a much weaker objective than correctness on an unspecified input space. That modeling decision will matter in the second exercise.

## The synthesis loop

Take an ordered list of candidates and an ordered suite of tests. A predicate $`B(c,x)` returns true when candidate $`c` passes test $`x`. The first remaining candidate is the current proposal. Its ordering could have come from any trained ranker. Look for the first failing test. If none exists, return the candidate. Otherwise remove it and filter the remaining list by the newly discovered test. Recur with one less unit of fuel. A unit of fuel pays for the examination of a single proposed candidate, regardless of the cost of finding a failure or filtering the list.
-/

variable {C X : Type}

def Valid (b : C → X → Bool) (xs : List X) (c : C) :=
  ∀ x ∈ xs, b c x = true

def failure (b : C → X → Bool) (c : C) :
    List X → Option X
  | [] => none
  | x :: xs => if b c x then failure b c xs else some x

def synth (b : C → X → Bool) (xs : List X) :
    Nat → List C → Option C
  | 0, _ => none
  | _+1, [] => none
  | n+1, c :: cs =>
    match failure b c xs with
    | none => some c
    | some x => synth b xs n (cs.filter (fun t => b t x))

/-!
## Local evidence

*Lemma 31.1.* If the failure scan returns nothing, the proposal is valid on the suite. If it returns a test, that test belongs to the suite and the proposal fails it.

*Proof.* Induct on the suite. For the empty suite validity is vacuous. For a passing head use the tail conclusion. A failure from the tail still belongs to the full list, and tail validity together with the head check gives full validity. A failing head is itself a witness.

*Lean.* failureSpec.
-/

theorem failureSpec (b : C → X → Bool) (c : C)
    (xs : List X) :
    match failure b c xs with
    | none => Valid b xs c
    | some x => x ∈ xs ∧ b c x = false := by
  induction xs with
  | nil => simp [failure, Valid]
  | cons x xs ih =>
    cases h : b c x with
    | false => simp [failure, h]
    | true =>
      rw [failure, ite_eq_left h]
      cases e : failure b c xs <;> rw [e] at ih
      · simp [Valid, h] at ih ⊢
        exact ih
      · exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩

/-!
*Theorem 31.2.* At every fuel level, a returned candidate belongs to the original list and passes the entire suite.

*Proof.* At zero fuel or on the empty list there is no return of a candidate. On a successful first proposal use Lemma 31.1 and head membership. Otherwise induction yields validity and membership in the filtered tail. Filter membership implies tail membership, which implies original membership. The second case needs no assumption about which test was selected.

*Lean.* synthSound.
-/

theorem synthSound (b : C → X → Bool) (xs : List X)
    (n : Nat) (cs : List C) (a : C)
    (h : synth b xs n cs = some a) :
    a ∈ cs ∧ Valid b xs a := by
  induction n generalizing cs with
  | zero => simp [synth] at h
  | succ n ih =>
    cases cs with
    | nil => simp [synth] at h
    | cons c cs =>
      have z := failureSpec b c xs
      rw [synth] at h
      cases e : failure b c xs <;> rw [e] at z h
      · change some c = some a at h
        cases h
        exact ⟨by simp, z⟩
      · obtain ⟨ha,va⟩ := ih _ h
        exact ⟨List.mem_cons_of_mem _
          (List.mem_filter.mp ha).1, va⟩

/-!
## Completeness at finite fuel

*Theorem 31.3.* Suppose a valid candidate appears somewhere in the initial list. With fuel at least the length of the list, synthesis returns some candidate.

*Proof.* Induct on fuel, tracking an arbitrary list with a valid witness. Zero fuel forces an empty list, impossible by membership. For a nonempty list the only difficult case is rejection. The failed test belongs to the suite. The witness cannot equal the head since it passes that test. It belongs to the tail and survives the filter. The filtered length is at most the old tail length, which fits the reduced budget. Apply induction with the same witness.

The returned candidate need not be the particular witness used for the proof. That is why the conclusion is existential. Combine it with the soundness result when the identity and validity of the output are both relevant.

*Lean.* synthComplete.
-/

theorem synthComplete (b : C → X → Bool) (xs : List X)
    (n : Nat) (cs : List C) (a : C)
    (ha : a ∈ cs) (va : Valid b xs a)
    (hn : cs.length ≤ n) :
    ∃ c, synth b xs n cs = some c := by
  induction n generalizing cs with
  | zero =>
    have h := List.length_pos_of_mem ha
    omega
  | succ n ih =>
    cases cs with
    | nil => simp at ha
    | cons c cs =>
      have z := failureSpec b c xs
      rw [synth]
      cases e : failure b c xs <;> rw [e] at z
      · exact ⟨c,rfl⟩
      · rename_i x
        change x ∈ xs ∧ b c x = false at z
        have h := va x z.1
        have m : a ∈ cs := by
          rcases List.mem_cons.mp ha with rfl | t
          · simp [h] at z
          · exact t
        apply ih _ (List.mem_filter.mpr ⟨m,h⟩)
        apply Nat.le_trans (List.length_filter_le _ _)
        simpa using hn

/-!
*Figure 31. One more test.*

Reading the first column of tests alone hides the distinction between the two programs. The second column supplies an eliminative counterexample.

## Exercises

*Exercise 31.1.* If a run with enough fuel returns nothing, give a certificate in words describing what is impossible.

*Hint.* Negate the existence premise of Theorem 31.3.

*Solution 31.1.* No listed candidate passes the whole suite. Otherwise Theorem 31.3 would supply a successful return on exactly the same inputs. The conclusion says nothing about candidates outside the list.

*Lean.* exhausted.
-/

theorem exhausted (b : C → X → Bool) (xs : List X)
    (n : Nat) (cs : List C) (hn : cs.length ≤ n)
    (h : synth b xs n cs = none) :
    ∀ c ∈ cs, ¬ Valid b xs c := by
  intro c hc vc
  obtain ⟨a,ha⟩ := synthComplete b xs n cs c hc vc hn
  rw [h] at ha
  contradiction

/-!
*Exercise 31.2.* Construct a finite instance where stronger testing changes the returned candidate despite an unchanged ranker and adequate fuel.

*Hint.* Predict the identity function on bits. Rank a constant program first.

*Solution 31.2.* With just false as input, constant false passes. Add true and the constant fails. The identity survives and passes the expanded suite. The check also evaluates the missed counterexample directly.

*Lean.* incompleteSuite.
-/

def matchesId (useId x : Bool) :=
  (if useId then x else false) == x

theorem incompleteSuite :
    synth matchesId [false] 2 [false,true] = some false ∧
    matchesId false true = false ∧
    synth matchesId [false,true] 2 [false,true] =
      some true := by
  decide

/-!
# 32. Counting the chances to succeed

A prover produces a pool of attempts. A paper reports that some fraction of problems are solved within a stated number of tries. What experiment does that fraction describe? Taking the first few attempts of a ranked list, drawing a fresh batch, and looking at a uniformly chosen subset of a stored pool are distinct protocols. The difference matters most when inference is expensive and a single pool must support several budget comparisons.

We formalize the last experiment. Read \[D-Code\] for the sampling estimator that motivates it and \[D-Prover\] for budgeted evaluation in mathematical reasoning. We will establish the exact count for a fixed pool. A statistical argument for using that number to estimate performance on future generations would have to model how the pool was obtained.

## Subsets of positions

Represent a pool by a list of candidates and a verifier by a Boolean predicate $`v`. No equality test on candidates is needed. An attempt is identified by its position. If two attempts contain the same text they are still two chances in this protocol. For a pool $`P` let $`S(P,k)` be the list of all size-$`k` selections, retaining the original order inside a selection.

At positive $`k` enumerate first the selections omitting the initial position, then those using it. For the latter, prepend the initial entry to each selection of one fewer from the tail. The unique choice at budget zero is the empty list. There are no positive-size choices from an empty pool.
-/

def picks : List C → Nat → List (List C)
  | _, 0 => [[]]
  | [], _+1 => []
  | c :: cs, k+1 =>
    picks cs (k+1) ++ (picks cs k).map (c :: ·)

def ways : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => ways n (k+1) + ways n k

/-!
*Lemma 32.1.* The number of selections is $`\binom{|P|}{k}`, with binomial coefficients defined by Pascal recursion and the two boundary values above.

*Proof.* Induct on the pool with the budget arbitrary. The cases of zero budget and empty pool are exactly the boundary conditions. In the remaining case the two lists concatenate and prepending an entry by mapping does not change a list length. Substitute the induction hypotheses and use the recursion.

*Lean.* pickCount.
-/

theorem pickCount (p : List C) (k : Nat) :
    (picks p k).length = ways p.length k := by
  induction p generalizing k with
  | nil => cases k <;> rfl
  | cons c t ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [picks, List.length_append, List.length_map,
        List.length_cons, ways, ih, ih]

/-!
## Filter first or sample first?

Let $`F(P)` be the list of failures and call a selection a miss if every member fails. There is a more informative assertion than equality of counts. The two procedures for generating misses agree even in enumeration order.
-/

def losers (v : C → Bool) (p : List C) :=
  p.filter (fun c => !(v c))

def miss (v : C → Bool) (s : List C) :=
  !(s.any v)

/-!
*Theorem 32.2.* Filtering $`S(P,k)` for misses gives $`S(F(P),k)`.

*Proof.* At zero budget the empty choice is a miss. For an empty pool with positive budget there are no choices. Split a nonempty pool at its head. Apply induction to the choices omitting the head. If the head passes, every choice using it is removed and the reduced pool omits the head. If it fails, a choice containing it misses precisely when its tail misses. Move that test through the operation of prepending, apply induction at the smaller budget and join the two lists back together.

*Lean.* prependMiss, filterPicks.
-/

theorem prependMiss (v : C → Bool) (c : C)
    (s : List (List C)) :
    (s.map (c :: ·)).filter (miss v) =
      if v c then [] else
        (s.filter (miss v)).map (c :: ·) := by
  induction s with
  | nil => simp
  | cons t s ih =>
    rw [List.map_cons, List.filter_cons, ih]
    cases h : v c <;>
      simp [miss, h, List.filter_cons]
    split <;> simp

theorem filterPicks (v : C → Bool) (p : List C)
    (k : Nat) :
    (picks p k).filter (miss v) =
      picks (losers v p) k := by
  induction p generalizing k with
  | nil => cases k <;> rfl
  | cons c t ih =>
    cases k with
    | zero => simp [picks, miss]
    | succ k =>
      rw [picks, List.filter_append, prependMiss, ih, ih]
      cases h : v c <;> simp [losers, h, picks]

/-!
## A fixed-pool score

*Corollary 32.3.* Let $`n` be the pool length and $`f` the number of failures. If $`H` counts the selections with at least one success, then

$$`H+\binom{f}{k}=\binom{n}{k}.`

When the denominator is positive the fixed-pool success fraction is the ratio $`H/\binom{n}{k}`.

*Proof.* A Boolean filter and its complement partition the length of any list, by induction and a case split on its head. Apply this to the list of all selections and the test for any success. The complementary list is exactly the miss list in Theorem 32.2. Apply Lemma 32.1 twice. To compute the ratio one may therefore use the difference of the two counts as the numerator.

*Lean.* splitLength, passCount.
-/

def hits (v : C → Bool) (p : List C) (k : Nat) :=
  ((picks p k).filter (fun s => s.any v)).length

theorem splitLength (b : C → Bool) (l : List C) :
    (l.filter b).length +
      (l.filter (fun c => !(b c))).length = l.length := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    cases h : b c <;> simp [h] <;> omega

theorem passCount (v : C → Bool) (p : List C)
    (k : Nat) :
    hits v p k + ways (losers v p).length k =
      ways p.length k := by
  have h := splitLength (fun s => s.any v) (picks p k)
  change hits v p k +
    ((picks p k).filter (miss v)).length =
    (picks p k).length at h
  rw [filterPicks, pickCount, pickCount] at h
  exact h

/-!
A high fixed-pool score is a statement about the verifier used to produce the bits. If it accepts a wrong specification, the sampling calculation faithfully measures success at the wrong task. In the setting of Chapters 29 and 30, the acceptance theorem supplies the precise semantic interpretation. In a benchmark with unit tests, Exercise 31.2 supplies a reason to scrutinize that interpretation.

*Figure 32. Three possible pairs.*

In the ranked pool of Exercise 32.1 only the last position succeeds. Selecting two distinct positions gives three cases. Top-two evaluation retains only the first row.

## Exercises

*Exercise 32.1.* Compare the top two attempts with a random pair in a pool ranked failure, failure, success.

*Hint.* Keep the ranked prefix and the list of selections as separate objects.

*Solution 32.1.* The first two positions miss. The three selections of two positions include two hits, one for each pairing of a failure with the success. The counts describe the same pool with different selection policies.

*Lean.* badRanking.
-/

theorem badRanking :
    let p := [false,false,true]
    miss id (p.take 2) = true ∧
    hits id p 2 = 2 ∧ (picks p 2).length = 3 := by
  decide

/-!
*Exercise 32.2.* Give a two-position pool where sampling twice with replacement permits a miss, while sampling twice without replacement guarantees a hit.

*Hint.* Enumerate ordered pairs for the protocol with replacement.

*Solution 32.2.* Use one failure and one success. Of the four ordered pairs, only failure followed by failure misses. The unique selection of two distinct positions contains a success. Both calculations keep the same verifier.

*Lean.* reuse.
-/

def pairsFrom (p : List C) :=
  p.flatMap (fun a => p.map (fun b => [a,b]))

theorem reuse :
    let p := [false,true]
    (pairsFrom p).length = 4 ∧
    (pairsFrom p).filter (miss id) = [[false,false]] ∧
    (picks p 2).length = 1 ∧ hits id p 2 = 1 := by
  decide

end X13.Reason

/-!
# 33. Counting the samples that can fool a learner
-/

namespace X13.Sample

/-!
A classifier has been chosen after examining a sample, and it classifies every observation correctly. How much evidence does that give about a new observation? Before doing probability calculations we need to specify what else the learner could have chosen. We will count all sample words on which even one poor candidate from a fixed list could have passed every check. The selected rule may depend on the order of the observations, the observed labels and the other candidates' behavior.

This chapter studies a finite form of the probably approximately correct learning question. For context on the role of simple consistent descriptions see Blumer and colleagues \[E-Occam\]. Our measure of the choices available to the learner is the actual length of a candidate list. We leave aside the representation of descriptions and the computational problem of finding a consistent rule.

## A distribution made of tickets

Let $`P` be a list of $`N` tickets. A ticket is an element of an arbitrary type $`X`, usually an already labeled observation. The same value may occur on several tickets. A rule $`h` is encoded by its check function on tickets, with true standing for correct. For a binary classifier $`c` the intended check on a labeled pair $`(u,y)` is the truth value of $`c(u)=y`. We permit other tests of correctness.

We sample with replacement. By a word of length $`n` we mean an ordered outcome of $`n` draws. In the counting measure every sequence of ticket positions has unit weight, even when several sequences give the same observed word. Define $`S_P f` by summing an integer score $`f` over the list, and $`C_{P,n} F` by the following recurrence on nonnegative integer scores of words.

$$`\begin{aligned} C_{P,0}F &= F([]),\\ C_{P,n+1}F &= S_P\bigl(x\mapsto C_{P,n}(d\mapsto F(x::d))\bigr). \end{aligned}`

Here $`x::d` means putting $`x` first. Call a word admissible when its length is right and every value belongs to $`P`. The distinction between admissibility and multiplicity matters. We use membership to state where the learner has obligations and use the counting recurrence to assign weights.
-/

variable {X : Type}

def sumOn : List X → (X → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumOn xs f

def trials (xs : List X) :
    Nat → (List X → Nat) → Nat
  | 0, f => f []
  | n+1, f => sumOn xs fun x =>
      trials xs n fun ds => f (x :: ds)

def admissible (xs : List X) (n : Nat)
    (ds : List X) : Prop :=
  ds.length = n ∧ ∀ x ∈ ds, x ∈ xs

/-!
*Lemma 33.1.* The count of a constant score $`a` is $`N^n a`. Counts preserve addition, and comparison of scores on admissible words suffices for comparison of counts.

*Proof.* First sum over tickets. A constant contributes the length times the constant. For addition regroup the two head scores with their respective tail sums. For comparison use the inequality at the first ticket and restrict the hypothesis to the remaining tickets. All three arguments start from the empty sum.

Induct next on the word length. At length zero inspect the empty word. To advance one step apply the induction hypotheses to scores obtained by fixing a first ticket. In the constant case this leaves a sum of $`N` copies of $`N^n a`. For comparison the first ticket belongs to the population and the remaining word has length $`n` with all entries in the population. Prepending gives exactly the admissibility needed to invoke the original comparison.

*Lean.* sumConst, sumAdd, sumMono, trialsConst, trialsAdd, trialsMono.
-/

theorem sumConst (xs : List X) (a : Nat) :
    sumOn xs (fun _ => a) = xs.length * a := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp [sumOn, ih, Nat.succ_mul, Nat.add_comm]

theorem sumAdd (xs : List X) (f g : X → Nat) :
    sumOn xs (fun x => f x + g x) =
    sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOn, ih]
    omega

theorem sumMono (xs : List X) (f g : X → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    apply Nat.add_le_add (h x List.mem_cons_self)
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

theorem trialsConst (xs : List X) (n a : Nat) :
    trials xs n (fun _ => a) = xs.length ^ n * a := by
  induction n with
  | zero => simp [trials]
  | succ n ih =>
    simp [trials, ih, sumConst, Nat.pow_succ',
      Nat.mul_assoc]

theorem trialsAdd (xs : List X) (n : Nat)
    (f g : List X → Nat) :
    trials xs n (fun d => f d + g d) =
    trials xs n f + trials xs n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [trials, ih, sumAdd]

theorem trialsMono (xs : List X) (n : Nat)
    (f g : List X → Nat)
    (h : ∀ d, admissible xs n d → f d ≤ g d) :
    trials xs n f ≤ trials xs n g := by
  induction n generalizing f g with
  | zero => exact h [] (by simp [admissible])
  | succ n ih =>
    rw [trials, trials]
    apply sumMono
    intro x hx
    apply ih
    rintro ds ⟨len, mem⟩
    apply h
    refine ⟨by simp [len], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact mem y hy

/-!
## Consistency and the error threshold

Write $`I` for the zero or one indicator and $`g(h)=S_P(I\circ h)` for the number of tickets a rule classifies correctly. Fix a natural cutoff $`q`. Call a rule poor when $`g(h)\le q`, including equality. In applications take $`q<N`. Call a rule consistent on a word when every entry passes its check. Define a failure for a list $`H` when some poor rule in it is consistent. This event makes sense even if no learner has yet been specified.
-/

def flag (b : Bool) : Nat := if b then 1 else 0

def good (xs : List X) (h : X → Bool) : Nat :=
  sumOn xs fun x => flag (h x)

def miss (xs : List X) (q : Nat) (h : X → Bool)
    (ds : List X) : Bool :=
  decide (good xs h ≤ q) && ds.all h

def failure (xs : List X) (q : Nat)
    (hs : List (X → Bool)) (ds : List X) : Bool :=
  hs.any fun h => miss xs q h ds

/-!
*Proposition 33.2.* For one fixed rule, the count of consistent words equals $`g(h)^n`. The count requiring both poverty and consistency is at most $`q^n`.

*Proof.* The empty word always passes. At positive length each accepting first ticket contributes the same count for the remaining word by induction, and each other first ticket contributes zero. Pulling the common multiplier through the ticket sum gives $`g(h)` times the preceding power. For the second statement, either the rule is poor and monotonicity of natural powers applies, or its contribution vanishes on all words.

*Lean.* sumScale, consistencyCount, oneRule.
-/

theorem sumScale (xs : List X) (f : X → Nat)
    (a : Nat) :
    sumOn xs (fun x => f x * a) = sumOn xs f * a := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn, ih, Nat.add_mul]

theorem consistencyCount (xs : List X) (n : Nat)
    (h : X → Bool) :
    trials xs n (fun d => flag (d.all h)) =
    good xs h ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (x : X) :
        trials xs n (fun d => flag ((x :: d).all h)) =
        flag (h x) * good xs h ^ n := by
      cases hx : h x
      · simp [hx, flag, trialsConst]
      · simp [hx, ih, show flag true = 1 from rfl]
    rw [trials, Nat.pow_succ']
    simp only [step, sumScale]
    rfl

theorem oneRule (xs : List X) (n q : Nat)
    (h : X → Bool) :
    trials xs n (fun d => flag (miss xs q h d)) ≤
    q ^ n := by
  by_cases e : good xs h ≤ q
  · simp only [miss, decide_eq_true e, Bool.true_and]
    rw [consistencyCount]
    exact Nat.pow_le_pow_left e n
  · simp [miss, e, flag, trialsConst]

/-!
*Theorem 33.3.* For any fixed list of $`M` candidates, the number of words admitting a consistent poor candidate is at most $`M q^n`.

*Proof.* The empty list contributes zero. A failure for a longer list occurs either through the first rule or through the tail. Its indicator is bounded by the sum of those indicators, including words where both are true. Compare and add counts using Lemma 33.1. Bound the first contribution by Proposition 33.2 and the remaining contribution by induction on the list. Combining gives the asserted length factor. This argument does not require independence between candidates.

*Lean.* flagOr, badCount.
-/

theorem flagOr (a b : Bool) :
    flag (a || b) ≤ flag a + flag b := by
  cases a <;> cases b <;> decide

theorem badCount (xs : List X) (n q : Nat)
    (hs : List (X → Bool)) :
    trials xs n (fun d => flag (failure xs q hs d)) ≤
    hs.length * q ^ n := by
  induction hs with
  | nil => simp [failure, flag, trialsConst]
  | cons h hs ih =>
    let f := fun d => flag (miss xs q h d)
    let g := fun d => flag (failure xs q hs d)
    apply Nat.le_trans
      (trialsMono xs n _ (fun d => f d + g d) ?_)
    · rw [trialsAdd, List.length_cons, Nat.succ_mul,
        Nat.add_comm (hs.length * _)]
      exact Nat.add_le_add (oneRule xs n q h) ih
    · exact fun _ _ => flagOr _ _

/-!
## Choosing after observing

*Corollary 33.4.* Suppose that on every admissible word a learner outputs a member of the list consistent on that word. At most $`M q^n` words give a poor output, out of $`N^n` draws of words counted with multiplicity.

*Proof.* The total count uses Lemma 33.1 with constant score one. On an admissible word giving a poor output, use the output itself to witness the list failure event. On every other admissible word the indicator to be bounded is zero. Compare counts and invoke Theorem 33.3.

*Lean.* wordCount, witnessFailure, learnerBound.
-/

theorem wordCount (xs : List X) (n : Nat) :
    trials xs n (fun _ => 1) = xs.length ^ n := by
  rw [trialsConst, Nat.mul_one]

theorem witnessFailure (xs : List X) (q : Nat)
    (hs : List (X → Bool)) (h : X → Bool)
    (d : List X) (mem : h ∈ hs) (fit : d.all h = true)
    (low : good xs h ≤ q) :
    failure xs q hs d = true := by
  exact List.any_eq_true.mpr
    ⟨h,mem,by simp [miss, fit, low]⟩

theorem learnerBound (xs : List X) (n q : Nat)
    (hs : List (X → Bool)) (learn : List X → X → Bool)
    (ok : ∀ d, admissible xs n d →
      learn d ∈ hs ∧ d.all (learn d) = true) :
    trials xs n (fun d =>
      flag (decide (good xs (learn d) ≤ q))) ≤
    hs.length * q ^ n := by
  refine Nat.le_trans ?_ (badCount xs n q hs)
  apply trialsMono
  intro d hd
  obtain ⟨mem, fit⟩ := ok d hd
  by_cases low : good xs (learn d) ≤ q
  · rw [witnessFailure xs q hs _ d mem fit low]
    simp [low]
  · simp [low, flag]

/-!
For a nonempty population we interpret confidence statements by relative counts. In this convention a failure tolerance $`a/b` with $`b>0` means the inequality obtained by multiplying the failure count by $`b` and the total count by $`a`. This convention avoids rounding an error tolerance to an attainable ticket count. The next exercise gives a direct design test in these units.

*Figure 33. Training and validation words.*

Letters represent sampled cases. A case may reappear in a word or in both words. Follow the information reaching the fitted candidate before using the validation argument of Chapter 34.

## Exercises

*Exercise 33.1.* Give a sufficient integer test on sample size for the list failure event to respect the prescribed tolerance $`a/b`. Evaluate it for $`N=8`, $`M=4`, $`q=4`, $`n=6` and tolerance $`1/16`.

*Hint.* Test the upper count before comparing actual counts.

*Solution 33.1.* Require $`b M q^n\le aN^n`. Multiplying Theorem 33.3 by $`b` and using the test proves the required comparison with the total from Corollary 33.4. The proposed numbers give equality in this sufficient test. Equality in the test alone is not being used to assert equality in the union bound.

*Lean.* tolerance, designCheck.
-/

theorem tolerance (xs : List X) (n q a b : Nat)
    (hs : List (X → Bool))
    (h : b * (hs.length * q ^ n) ≤ a * xs.length ^ n) :
    b * trials xs n (fun d => flag (failure xs q hs d))
      ≤ a * trials xs n (fun _ => 1) := by
  rw [wordCount]
  exact Nat.le_trans
    (Nat.mul_le_mul_left b (badCount xs n q hs)) h

theorem designCheck :
    16 * (4 * 4 ^ 6) = 1 * 8 ^ 6 := by decide

/-!
*Exercise 33.2.* Prove that the count bound is sharp for a list consisting of a single candidate, when the cutoff equals its number of correct tickets. Include the case of no observations.

*Hint.* Simplify the search over a list of length one before taking counts.

*Solution 33.2.* The sole candidate qualifies as poor by equality, so failure is exactly its consistency event. Apply the exact formula of Proposition 33.2, which uses the empty word as its initial case. A single rule therefore already realizes the full power term of the bound.

*Lean.* exactSingle.
-/

theorem exactSingle (xs : List X) (n : Nat)
    (h : X → Bool) :
    trials xs n (fun d =>
      flag (failure xs (good xs h) [h] d)) =
    good xs h ^ n := by
  simpa [failure, miss] using consistencyCount xs n h

/-!
# 34. Selection with and without a holdout

A research group proposes several models after a training run. The number of proposals varies with the run. The group may discard all of them if each makes at least one error on a separate validation sample. Otherwise the group selects a model with no validation errors and publishes the result. Should the confidence calculation charge for the number of models one could have proposed, the number actually proposed or just the one published?

The answer depends on which data were available to the person assembling the list. We study an explicit order of information. The analyst sees a training word $`t`, writes a list $`H(t)`, and only then sees a validation word $`d`. Selection can use both words. At the end of the chapter we violate the order of information while keeping the visible list as short as possible.

For an entry to research on repeated validation and the problem of adaptive queries, see Dwork and coauthors \[E-Hold\]. Our question is narrower. We prove an exact counting bound for a single round of selection with a strict criterion of zero observed errors. We do not analyze an interactive mechanism for returning many numerical scores.

## A separate population for validation

Write $`P` for a training population of size $`R` and $`V` for a validation population of size $`N`. The words have lengths $`m` and $`k`, respectively. The training tickets need not even have the same type as the validation tickets. In a transfer setting the training tickets could contain auxiliary measurements that will be unavailable during deployment. Every measure of correctness here refers to the validation population $`V`.

Independent sampling in this chapter means using the nested count

$$`C_{P,m}\bigl(t\mapsto C_{V,k}(d\mapsto F(t,d))\bigr).`

The inner population and the length of the validation word are fixed before training. A selection policy returns either a rule or an abstention. We count a bad report only when a rule is returned and it is poor at cutoff $`q` on $`V`. The obligation for reporting is membership in the proposed list and consistency on the validation word. We impose no consistency requirement on the training word. This allows procedures that use the training word only to choose among model families.
-/

variable {Y : Type}

abbrev Propose (Y X : Type) := List Y → List (X → Bool)

abbrev Select (Y X : Type) :=
  List Y → List X → Option (X → Bool)

def protocol (p : List Y) (v : List X) (m k : Nat)
    (pool : Propose Y X) (pick : Select Y X) : Prop :=
  ∀ t, admissible p m t →
  ∀ d, admissible v k d →
  ∀ h, pick t d = some h →
    h ∈ pool t ∧ d.all h = true

def reported (v : List X) (q : Nat) :
    Option (X → Bool) → Nat
  | none => 0
  | some h => flag (decide (good v h ≤ q))

def reports (p : List Y) (v : List X) (m k q : Nat)
    (pick : Select Y X) : Nat :=
  trials p m fun t =>
    trials v k fun d => reported v q (pick t d)

/-!
*Proposition 34.1.* Fix an admissible training word $`t` and a policy obeying the protocol. At most $`|H(t)|q^k` validation words give a bad report.

*Proof.* Compare the indicator of a bad report to the failure indicator for the list fixed by $`t`. Abstention contributes zero. For a reported rule the protocol gives list membership and consistency. If the rule is poor it witnesses failure on this validation word. If the rule is good enough to avoid the cutoff its contribution is again zero. Apply the comparison of counts from Lemma 33.1 on admissible validation words and then Theorem 33.3 for this fixed list.

*Lean.* afterTraining.
-/

theorem afterTraining (p : List Y) (v : List X)
    (m k q : Nat) (pool : Propose Y X) (pick : Select Y X)
    (ok : protocol p v m k pool pick)
    (t : List Y) (ht : admissible p m t) :
    trials v k (fun d => reported v q (pick t d)) ≤
    (pool t).length * q ^ k := by
  refine Nat.le_trans ?_ (badCount v k q (pool t))
  apply trialsMono
  intro d hd
  cases e : pick t d with
  | none => exact Nat.zero_le _
  | some h =>
    obtain ⟨mem, fit⟩ := ok t ht d hd h e
    by_cases low : good v h ≤ q
    · rw [witnessFailure v q _ h d mem fit low]
      simp [reported, low]
    · simp [reported, low, flag]

/-!
## Charging for the number proposed

*Theorem 34.2.* There are $`R^m N^k` pairs of words with multiplicities. Under the protocol, the count of bad reports is bounded by

$$`\bigl(C_{P,m}(t\mapsto |H(t)|)\bigr)q^k.`

In particular if every admissible training word produces at most $`K` proposals, the count is at most $`R^m K q^k`.

*Proof.* The total uses the count of ones on validation words, followed by the count of that constant on training words. For the first inequality sum Proposition 34.1 over training words using the comparison lemma. To extract the common factor $`q^k`, first check the corresponding equality for an arbitrary multiplier. At word length zero evaluate the score directly. Otherwise use induction on the remaining word after fixing the first ticket, then pull the multiplier out of the ticket sum as in Proposition 33.2. For the uniform bound compare the list length score to the constant $`K` before multiplying by $`q^k`.

*Lean.* pairCount, trialsScale, varyingBound, uniformBound.
-/

theorem pairCount (p : List Y) (v : List X) (m k : Nat) :
    trials p m (fun _ => trials v k (fun _ => 1)) =
    p.length ^ m * v.length ^ k := by
  rw [wordCount, trialsConst]

theorem trialsScale (p : List Y) (m : Nat)
    (f : List Y → Nat) (a : Nat) :
    trials p m (fun t => f t * a) =
    trials p m f * a := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [trials, ih, sumScale]

theorem varyingBound (p : List Y) (v : List X)
    (m k q : Nat) (pool : Propose Y X) (pick : Select Y X)
    (ok : protocol p v m k pool pick) :
    reports p v m k q pick ≤
    trials p m (fun t => (pool t).length) * q ^ k := by
  rw [← trialsScale]
  exact trialsMono p m _ _
    (afterTraining p v m k q pool pick ok)

theorem uniformBound (p : List Y) (v : List X)
    (m k q cap : Nat)
    (pool : Propose Y X) (pick : Select Y X)
    (ok : protocol p v m k pool pick)
    (size : ∀ t, admissible p m t →
      (pool t).length ≤ cap) :
    reports p v m k q pick ≤
    p.length ^ m * cap * q ^ k := by
  apply Nat.le_trans (varyingBound p v m k q pool pick ok)
  apply Nat.mul_le_mul_right
  rw [← trialsConst]
  exact trialsMono p m _ _ size

/-!
In using the joint bound, keep the denominator in view. It counts all pairs of words including those where the analyst made no report. To study a question about published models conditional on publication one would need the count of pairs producing a report. No lower bound on the publication frequency is part of this protocol.

A second reporting choice is between the conditional guarantee and the joint one. For a reader who knows the training word and the proposal list before validation, Proposition 34.1 gives the relevant bound. For a reader planning to repeat the whole experiment, including training, Theorem 34.2 addresses a different question. To use its first bound one needs information about the distribution of proposal counts over potential training runs. In a study with a hard resource limit the second bound may be easier to apply.

These distinctions also suggest a way to specify a formal interface between two research teams. The training team needs to deliver the list before the validation sample is drawn. The validation team may perform arbitrary comparisons of the surviving proposals, but its final report has to be accompanied by evidence of membership and a perfect validation score. Abstention is an explicit outcome of this interface.

## Allowing the proposal to see the test

We now give the validation word to the proposal mechanism itself. For a word $`d`, let the memorizing rule $`h_d` accept precisely those tickets whose values occur in $`d`. Its check may be interpreted as a classifier evaluated on a population in which every correct label is positive. Take the proposed list to consist solely of $`h_d`. Assume throughout this construction that equality on tickets is decidable.
-/

variable [DecidableEq X]

def memorize (d : List X) (x : X) : Bool :=
  decide (x ∈ d)

/-!
*Lemma 34.3.* The memorizing rule is consistent on its defining word. If the population has no duplicate values, it accepts at most $`|d|` tickets from that population.

*Proof.* Membership gives consistency at each entry. For the count, start with a rule checking equality to one specified value $`a`. Induct on the population. If the first ticket equals $`a`, every remaining contribution vanishes by the hypothesis excluding duplicates. Otherwise apply induction to the remaining tickets.

Now induct on the defining word. The empty word accepts nothing. Adding a first entry $`a` gives the disjunction of the equality check for $`a` and the old memorizing rule. Bound its indicator by the sum of the indicators, then sum over the population. The first contribution is at most one by the preceding argument and the second is at most the previous length. The defining word is allowed to repeat values.

*Lean.* remembers, singleTicket, memorySize.
-/

theorem remembers (d : List X) :
    d.all (memorize d) = true := by
  apply List.all_eq_true.mpr
  exact fun _ mem => decide_eq_true mem

theorem singleTicket (v : List X) (a : X)
    (nd : v.Nodup) :
    good v (fun x => decide (x = a)) ≤ 1 := by
  unfold good
  induction v with
  | nil => exact Nat.zero_le _
  | cons x v ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    rw [sumOn]
    by_cases e : x = a
    · subst x
      have small := sumMono v
        (fun y => flag (decide (y = a))) (fun _ => 0)
        (by
          intro y hy
          have ne : y ≠ a := fun h => absent (h ▸ hy)
          simp [ne, flag])
      rw [sumConst, Nat.mul_zero] at small
      simp only [Nat.eq_zero_of_le_zero small]
      simp [flag]
    · simpa [e, flag] using ih tail

theorem memorySize (v d : List X) (nd : v.Nodup) :
    good v (memorize d) ≤ d.length := by
  induction d with
  | nil => simp [good, memorize, flag, sumConst]
  | cons a d ih =>
    let f := fun x => flag (decide (x = a))
    let g := fun x => flag (memorize d x)
    unfold good
    apply Nat.le_trans
      (sumMono v _ (fun x => f x + g x) ?_)
    · rw [sumAdd, List.length_cons, Nat.add_comm d.length]
      exact Nat.add_le_add (singleTicket v a nd) ih
    · intro x _
      simpa [memorize, f, g] using
        flagOr (decide (x = a)) (memorize d x)

/-!
*Theorem 34.4.* On a validation population of distinct values, at cutoff $`q=k` the list containing the memorizing rule for the validation word fails on all $`N^k` words of length $`k`.

*Proof.* Each admissible word has length $`k`. By Lemma 34.3 its rule accepts at most $`k` tickets and passes every check on the word, so it witnesses failure for the singleton list there. The failure indicator agrees with the constant one on admissible words. Apply comparison of counts in both directions and use the total count of words.

*Lean.* trialsAgree, leak.
-/

omit [DecidableEq X] in
theorem trialsAgree (v : List X) (k : Nat)
    (f g : List X → Nat)
    (same : ∀ d, admissible v k d → f d = g d) :
    trials v k f = trials v k g := by
  apply Nat.le_antisymm
  · exact trialsMono v k f g fun d h => by simp [same d h]
  · exact trialsMono v k g f fun d h => by simp [same d h]

theorem leak (v : List X) (k : Nat) (nd : v.Nodup) :
    trials v k (fun d =>
      flag (failure v k [memorize d] d)) =
    v.length ^ k := by
  rw [← wordCount]
  apply trialsAgree
  intro d hd
  have poor := memorySize v d nd
  rw [hd.1] at poor
  rw [witnessFailure v k _ (memorize d) d
    List.mem_cons_self (remembers d) poor]
  rfl

/-!
The interesting regime for this counterexample is $`k<N`. The validation set is sampled with replacement even though the population has distinct values. In the design of a study it is worth recording who had permission to see the validation word, including analysts assembling proposed models. Merely counting the number of candidates in the final report leaves this aspect of the design undocumented.

## Exercises

*Exercise 34.1.* Specialize to a population containing the four distinct integers from zero to three and a validation word of length two. Compare the failure counts at cutoff two for a single preselected rule accepting the two smallest integers and a single rule obtained by memorizing the validation word.

*Hint.* Use the singleton equality from Chapter 33 for the first count and the universal failure theorem for the second.

*Solution 34.1.* The fixed rule accepts exactly two tickets. Its count is the square of two, hence four. The memorizing rule gives failure on all sixteen words by Theorem 34.4. The declared list length is one in each calculation, but only the first calculation uses one fixed rule across the sample space.

*Lean.* fourTickets, fixedFour, leakedFour.
-/

def four : List Nat := [0, 1, 2, 3]

def firstTwo (x : Nat) : Bool := decide (x < 2)

theorem fourTickets : good four firstTwo = 2 := by decide

theorem fixedFour :
    trials four 2 (fun d =>
      flag (failure four 2 [firstTwo] d)) = 4 := by
  have h := exactSingle four 2 firstTwo
  rw [fourTickets] at h
  exact h

theorem leakedFour :
    trials four 2 (fun d =>
      flag (failure four 2 [memorize d] d)) = 16 :=
  leak four 2 (by decide)

/-!
*Exercise 34.2.* A colleague suggests declaring a larger fixed list before validation so that every memorizing rule that might be used already belongs to it. Derive a necessary lower bound on the length $`M` of such a list for a population of distinct values. Give the result without dividing by a possibly zero quantity.

*Hint.* Use the colleague's list in a learner guarantee with the validation word playing the role of a training sample.

*Solution 34.2.* The proposed coverage condition and the consistency identity in Lemma 34.3 allow us to use Corollary 33.4 with the learner that returns the memorizing rule. At cutoff $`k` this learner returns a poor rule on every admissible word by the acceptance bound. Therefore its poor output count equals $`N^k`. Corollary 33.4 bounds that same count by $`M k^k`, giving $`N^k\le M k^k`. This is a necessary condition on a repair by predeclaring candidates. We do not assert that any list meeting the inequality will cover all of the possible outputs.

*Lean.* coverCost.
-/

theorem coverCost (v : List X) (k : Nat) (nd : v.Nodup)
    (hs : List (X → Bool))
    (covers : ∀ d, admissible v k d → memorize d ∈ hs) :
    v.length ^ k ≤ hs.length * k ^ k := by
  have upper := learnerBound v k k hs memorize
    (fun d hd => ⟨covers d hd, remembers d⟩)
  rw [← wordCount]
  refine Nat.le_trans ?_ upper
  apply trialsMono
  intro d hd
  have poor := memorySize v d nd
  rw [hd.1] at poor
  simp [poor, flag]

end X13.Sample

/-!
# 35. Certifying a transport plan
-/

namespace X13.Transport

/-!
A classifier predicts a distribution over object labels. One evaluation rule might charge for the total probability assigned to wrong labels. Another might ask which mistakes it made. A probability assigned to a near synonym may deserve much less penalty than the same probability assigned to a physically incompatible class. How should that preference enter the comparison when the reference labels also carry uncertainty?

The transport formulation treats a prediction as a supply of mass and a reference as a set of demands. A table records how much of each predicted label to use for each reference label. Each cell incurs a cost per unit according to a specified relation between the labels. The criterion asks for the least total charge. Frogner and coauthors investigate a Wasserstein loss in multilabel learning, including regularization and an extension to unnormalized measures \[F-Labels\]. We study the exact balanced objective. We allow counts, but insist that the entire supply and demand be accounted for.

An optimizer might return a candidate along with a plot of the progress of an iterative algorithm. What would let a reader check the answer without running that algorithm? We will ask for two additional vectors. Their entries have the interpretation of prices attached to the endpoints of each assignment. Our aim is to turn local comparisons between prices and cell costs into an exact global guarantee.

## Finite masses and local constraints

Use $`n` source bins and $`m` target bins numbered from zero. Write $`p_i` for supply and $`q_j` for demand. A plan $`w` joins them when $`w_{ij}\geq 0` on the rectangle and its marginals satisfy

$$`\sum_{j<m}w_{ij}=p_i,\qquad \sum_{i<n}w_{ij}=q_j .`

Every sum in the chapter refers to the specified active indices. Arrays are functions on the natural numbers with unrestricted values outside that region. This convention permits the same definitions to handle different rectangular dimensions and the empty range. Exact rational entries let the checker evaluate numerical certificates and reason symbolically about arbitrary competitors with the same definitions.

For an observable $`f` and a cost table $`c`, use the notation

$$`\begin{aligned} R_p(f)&=\sum_i p_i f_i,\\ C_w(c)&=\sum_i\sum_j w_{ij}c_{ij}. \end{aligned}`

We call the first expression a risk when $`f` is a loss. Under the counts convention it is a total loss. Neither the proof rules for these functionals nor the definition of a plan require a metric on labels. In a benchmark the interpretation of the costs still needs separate justification. A checker can only certify the submitted criterion.
-/

abbrev Law := Nat → Rat
abbrev Table := Nat → Law

def total : Nat → Law → Rat
  | 0, _ => 0
  | n+1, f => total n f + f n

structure Joins (n m : Nat) (p q : Law) (w : Table)
    : Prop where
  pos : ∀ i j, i < n → j < m → 0 ≤ w i j
  row : ∀ i, i < n → total m (w i) = p i
  col : ∀ j, j < m →
    total n (fun i => w i j) = q j

def risk (n : Nat) (p f : Law) :=
  total n (fun i => p i * f i)

def cost (n m : Nat) (w c : Table) :=
  total n (fun i => total m (fun j => w i j * c i j))

variable {n m l : Nat} {p q r : Law} {w z : Table}

/-!
*Lemma 35.1.* Every plan joining $`p` to $`q` preserves total mass. When a cell charge is a sum $`f_i+g_j` of endpoint prices, its total cost is $`R_p(f)+R_q(g)`.

*Proof.* We use finite summation with the empty sum equal to zero. Adding a last term gives by induction the rules for summing zero, adding functions, pulling out a fixed factor and replacing or bounding terms on the active range. To interchange two sums, induct on the second range. Its last column contributes the sum of that column, and the other columns interchange by induction.

Summing the row equations gives the supply total. Interchanging the two sums and applying the column equations gives the demand total. For prices, distribute the mass over the two addends in each cell. The term with $`f_i` uses the row sum with $`f_i` pulled out. Interchange the sums in the term with $`g_j` and use the same argument on each column. The two expressions are the claimed risks.

*Lean.* totalEq, totalLe, totalZero, totalAdd, totalMul, swapSum, equalMass, costAdd, endpointCost.
-/

theorem totalEq (n : Nat) {f g : Law}
    (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)),
        h n (by omega)]

theorem totalLe (n : Nat) {f g : Law}
    (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [total, total]
    grind

theorem totalZero (n : Nat) :
    total n (fun _ => 0) = 0 := by
  induction n <;> simp_all [total] <;> grind

theorem totalAdd (n : Nat) (f g : Law) :
    total n (fun i => f i + g i) =
    total n f + total n g := by
  induction n with
  | zero => rw [total, total, total] <;> grind
  | succ n ih =>
    simp only [total, ih]
    grind

theorem totalMul (n : Nat) (f : Law) (a : Rat) :
    total n (fun i => f i * a) = total n f * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Rat.add_mul]

theorem swapSum (n m : Nat) (u : Table) :
    total n (fun i => total m (u i)) =
    total m (fun j => total n (fun i => u i j)) := by
  induction m with
  | zero => simp only [total, totalZero]
  | succ m ih =>
    simp only [total]
    rw [totalAdd, ih]

theorem equalMass (h : Joins n m p q w) :
    total n p = total m q := by
  rw [← totalEq n h.row, swapSum]
  exact totalEq m h.col

theorem costAdd (n m : Nat) (w a b : Table) :
    cost n m w (fun i j => a i j + b i j) =
    cost n m w a + cost n m w b := by
  simp only [cost, Rat.mul_add, totalAdd]

theorem endpointCost (h : Joins n m p q w)
    (f g : Law) :
    cost n m w (fun i j => f i + g j) =
    risk n p f + risk m q g := by
  rw [costAdd n m w (fun i _ => f i) (fun _ j => g j)]
  unfold cost risk
  congr 1
  · apply totalEq
    intro i hi
    rw [totalMul, h.row i hi]
  · rw [swapSum]
    apply totalEq
    intro j hj
    rw [totalMul, h.col j hj]

/-!
## A two-sided certificate

Call prices feasible if $`f_i+g_j\leq c_{ij}` in every active cell. The prices may be negative. In an application it is helpful to think of them as accounting entries, with credits allowed. A lower bound obtained from prices will have to apply even to a plan that uses quite different cells from the one under consideration.

*Theorem 35.2.* For feasible prices and any plan joining $`p` to $`q`,

$$`R_p(f)+R_q(g)\leq C_w(c).`

Suppose a particular joining plan has $`w_{ij}=0` or $`c_{ij}=f_i+g_j` in every cell. Then it attains the bound and minimizes cost over all joining plans.

*Proof.* Multiply each price inequality by the nonnegative mass in that cell. The finite sum of the resulting inequalities bounds the cost below by the total charge associated with endpoint prices. Lemma 35.1 evaluates the latter independently of the chosen plan. On the proposed support, check equality after multiplication. A zero cell contributes zero to both sums. Every other cell has its cost equal to its endpoint charge. Summation gives equality for the proposed plan. Apply the lower bound to an arbitrary competitor and replace the common bound by this exact value.

*Lean.* weakDual, exactCost, optimal.
-/

def Feasible (n m : Nat) (c : Table) (f g : Law) :=
  ∀ i j, i < n → j < m → f i + g j ≤ c i j

def Tight (n m : Nat) (w c : Table) (f g : Law) :=
  ∀ i j, i < n → j < m →
    w i j = 0 ∨ c i j = f i + g j

variable {f g : Law} {c : Table}

theorem weakDual (h : Joins n m p q w)
    (d : Feasible n m c f g) :
    risk n p f + risk m q g ≤ cost n m w c := by
  rw [← endpointCost h]
  apply totalLe
  intro i hi
  apply totalLe
  intro j hj
  exact Rat.mul_le_mul_of_nonneg_left (d i j hi hj)
    (h.pos i j hi hj)

theorem exactCost (h : Joins n m p q w)
    (s : Tight n m w c f g) :
    cost n m w c = risk n p f + risk m q g := by
  rw [← endpointCost h]
  apply totalEq
  intro i hi
  apply totalEq
  intro j hj
  rcases s i j hi hj with a | a
  · simp [a]
  · rw [a]

theorem optimal (h : Joins n m p q w)
    (d : Feasible n m c f g) (s : Tight n m w c f g)
    (v : Joins n m p q z) :
    cost n m w c ≤ cost n m z c := by
  rw [exactCost h s]
  exact weakDual v d

/-!
The distinction between feasibility and tightness matters when auditing a numerical result. A sparse list of occupied cells can be convenient for the equality check. The price inequalities in Theorem 35.2 have a different domain. A report that omits the empty cells leaves open whether a competitor can take advantage of a low cost there. For a broader treatment of the finite transport linear programs, see \[F-OT\]. Our certificate presumes the prices are supplied. This chapter does not establish strong duality, a procedure for finding prices, or an error analysis of floating point prices.

*Figure 35. A transport plan in mass units.*

Labels on the links give flows, with eight units of mass in total. Divide by eight for probability units. The two margins play different roles in a coupling certificate.

## Exercises

*Exercise 35.1.* Let supplies be $`(3,1)`, demands $`(1,3)`, and charge one unit for each mismatch. Verify the candidate with rows $`(1,2)` and $`(0,1)`. Find its exact cost and prove its optimality even against fractional plans.

*Hint.* Use a positive price on the first source and an equal credit on the first destination.

*Solution 35.1.* All four entries are nonnegative. The row sums are three and one, the column sums one and three. Take $`f=(1,0)` and $`g=(-1,0)`. The price sums in row order are $`0,1,-1,0`. The only strict inequality occurs at the unused cell in the second row and first column. The two occupied off-diagonal mass units incur the entire cost, giving two. Theorem 35.2 compares this plan with every rational competitor, with no integrality condition.

*Lean.* twoBins, twoValue, twoOptimal.
-/

def bins (a b : Rat) : Law :=
  fun i => if i = 0 then a else b

def shipment : Table :=
  fun i => if i = 0 then bins 1 2 else bins 0 1

def mismatch : Table :=
  fun i => if i = 0 then bins 0 1 else bins 1 0

theorem twoBins :
    Joins 2 2 (bins 3 1) (bins 1 3) shipment := by
  constructor
  · intro i j _ _
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [shipment, bins, hi, hj] <;> grind
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [total, shipment, bins] <;> grind
  · intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;>
      simp [total, shipment, bins] <;> grind

theorem twoValue : cost 2 2 shipment mismatch = 2 := by
  simp [cost, total, shipment, mismatch, bins] <;> grind

theorem twoOptimal
    (v : Joins 2 2 (bins 3 1) (bins 1 3) z) :
    cost 2 2 shipment mismatch ≤ cost 2 2 z mismatch := by
  apply optimal twoBins (f := bins 1 0)
    (g := bins (-1) 0) _ _ v
  · intro i j _ _
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [mismatch, bins, hi, hj] <;> grind
  · intro i j _ _
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [shipment, mismatch, bins, hi, hj] <;> grind

/-!
*Exercise 35.2.* The cost designer adds a tax $`a_i` at the origin and a surcharge $`b_j` at the destination. Can this reverse a comparison between two plans for the same supply and demand?

*Hint.* Evaluate the extra bill once for each plan, keeping the two original costs symbolic.

*Solution 35.2.* Distribute the product over the original cost and the tax terms. By Lemma 35.1 the extra bill is $`R_p(a)+R_q(b)` for each plan. Adding the same rational number preserves the comparison, and subtracting it recovers the original comparison. Hence the weak order is unchanged in both directions. The proof permits rebates of any size.

*Lean.* sameRanking.
-/

theorem sameRanking (h : Joins n m p q w)
    (v : Joins n m p q z) (a b : Law) (c : Table) :
    let d := fun i j => c i j + (a i + b j)
    cost n m w d ≤ cost n m z d ↔
      cost n m w c ≤ cost n m z c := by
  dsimp only
  rw [costAdd n m w c, costAdd n m z c,
      endpointCost h, endpointCost v]
  grind

/-!
*Exercise 35.3.* A solver stops before all its occupied cells are tight. It provides a joining plan, feasible prices, and a check that its bill is at most $`\varepsilon` above the quoted dual value. Produce a statement comparing the plan to all competitors, without defining a minimum or invoking existence of an optimizer.

*Hint.* Decide which direction the competitor inequality must face before combining the two bounds.

*Solution 35.3.* Fix an arbitrary competitor. Its bill is at least the quoted value by Theorem 35.2. Add $`\varepsilon` to both sides of this inequality. The solver's upper bound is now at most the competitor's bill plus $`\varepsilon`, as required. The hypothesis concerns a gap between two numbers. No threshold on the individual positive cells was used.

*Lean.* gapBound.
-/

theorem gapBound (h : Joins n m p q w)
    (d : Feasible n m c f g) (e : Rat)
    (a : cost n m w c ≤ risk n p f + risk m q g + e)
    (v : Joins n m p q z) :
    cost n m w c ≤ cost n m z c + e := by
  have b := weakDual v d
  have t := weakDual h d
  grind

/-!
# 36. Distribution shift through an intermediate population

An evaluation system knows which source examples resemble which calibration examples. A later audit has a different matching from calibration examples to deployment examples. The two studies share the same weighted calibration sample, but no direct matching of source to deployment. We would like a bound on the increase in loss of a fixed predictor. In particular, a conclusion that requires evaluating labels on all the calibration examples may be unusable.

There are two design choices. First, specify how much change in the example should be charged along each leg. Then specify what relation a direct source to deployment cost must bear to those two tables. These choices concern the data. The relationship between change in an example and change in its loss will be a separate assumption about the predictor and evaluation rule.

We work with a finite, exact version of a coupling construction used in the triangle inequality for Wasserstein distance \[F-OT\]. The result takes arbitrary plans as input. We never call a solver, even implicitly. This is convenient for comparing audits that use different cost tables and might include many repeated examples.

## Routing mass through a common marginal

Write $`p,q,r` for the masses on the source, middle and deployment sites, with dimensions $`n,m,\ell`. Let $`w` join $`p` to $`q` and $`z` join $`q` to $`r`. Require strict positivity of every active middle mass $`q_j`. Define

$$`\begin{aligned} T_{ijk}&=w_{ij}q_j^{-1}z_{jk},\\ u_{ik}&=\sum_{j<m}T_{ijk}. \end{aligned}`

Interpret $`z_{jk}/q_j` as the fraction of the arrivals at site $`j` routed to site $`k`. The prescription for forwarding is independent of the origin of an arriving unit. This is one choice of matching through the intermediate population. It makes no assertion about the actual histories of individuals.

If two studies used the same site names but assigned different weights to those sites, the hypotheses require further work. A mismatch between marginals cannot simply be hidden by using the weights from one study to compute both denominators. Likewise, a report containing middle sites of zero weight needs a separate treatment before invoking the result.
-/

abbrev Cube := Nat → Table

def link (q : Law) (w z : Table) : Cube :=
  fun i j k => w i j * (q j)⁻¹ * z j k

def glue (m : Nat) (q : Law) (w z : Table) : Table :=
  fun i k => total m (fun j => link q w z i j k)

def Full (m : Nat) (q : Law) :=
  ∀ j, j < m → 0 < q j

/-!
*Theorem 36.1.* Under these conditions $`T` is nonnegative, its first two coordinates have joint mass $`w`, and its last two have joint mass $`z`. The direct table $`u` joins $`p` to $`r`.

*Proof.* The three factors of $`T` are nonnegative because the middle mass is positive and both plans are nonnegative. Holding $`i,j` fixed and summing over $`k` replaces $`z_{jk}` by its row total $`q_j`. Cancelling leaves $`w_{ij}`. Holding $`j,k` fixed and summing over $`i` replaces $`w_{ij}` by its column total $`q_j`, leaving $`z_{jk}`.

Each entry of $`u` sums nonnegative terms. Its row sum at $`i` interchanges the sums over $`j` and $`k` to yield the row sum of $`w`, which is $`p_i`. Interchanging the sums over $`i` and $`j` in the column sum at $`k` gives the column sum of $`z`, which is $`r_k`.

*Lean.* totalLeft, linkPos, sumLast, sumFirst, glueJoins.
-/

theorem totalLeft (n : Nat) (a : Rat) (f : Law) :
    total n (fun i => a * f i) = a * total n f := by
  simp only [Rat.mul_comm a, totalMul]

theorem linkPos (h : Joins n m p q w)
    (v : Joins m l q r z) (e : Full m q)
    (i j k : Nat) (hi : i < n) (hj : j < m)
    (hk : k < l) : 0 ≤ link q w z i j k := by
  apply Rat.mul_nonneg _ (v.pos j k hj hk)
  apply Rat.mul_nonneg (h.pos i j hi hj)
  exact Rat.le_of_lt (Rat.inv_pos.mpr (e j hj))

theorem sumLast (v : Joins m l q r z)
    (e : Full m q) (w : Table) (i j : Nat) (hj : j < m) :
    total l (link q w z i j) = w i j := by
  have a := Rat.mul_inv_cancel (q j) (by
    have := e j hj
    grind)
  unfold link
  rw [totalLeft, v.row j hj, Rat.mul_assoc,
      Rat.mul_comm _ (q j), a, Rat.mul_one]

theorem sumFirst (h : Joins n m p q w)
    (e : Full m q) (z : Table) (j k : Nat) (hj : j < m) :
    total n (fun i => link q w z i j k) = z j k := by
  have a := Rat.mul_inv_cancel (q j) (by
    have := e j hj
    grind)
  unfold link
  rw [totalMul, totalMul, h.col j hj, a, Rat.one_mul]

theorem glueJoins (h : Joins n m p q w)
    (v : Joins m l q r z) (e : Full m q) :
    Joins n l p r (glue m q w z) := by
  constructor
  · intro i k hi hk
    rw [← totalZero m]
    exact totalLe m (fun j hj =>
      linkPos h v e i j k hi hj hk)
  · intro i hi
    unfold glue
    rw [swapSum, ← h.row i hi]
    exact totalEq m (sumLast v e w i)
  · intro k hk
    unfold glue
    rw [swapSum, ← v.col k hk]
    exact totalEq m (fun j hj => sumFirst h e z j k hj)

/-!
## Three ways to charge a journey

Let $`a_{ij}` and $`b_{jk}` charge the two legs. Let $`c_{ik}` be a direct charge. The compatibility requirement is

$$`c_{ik}\leq a_{ij}+b_{jk}`

for every active triple. This expresses a triangle comparison without requiring the three spaces to have a common set of labels. For the proof define a journey bill by

$$`B(D)=\sum_i\sum_j\sum_k T_{ijk}D_{ijk}.`

The ordering of these sums matters for the formal argument. In particular, a table that ignores the middle coordinate has no reason to factor out of the innermost sum. The proof must bring the appropriate summation inward first.

*Theorem 36.2.* Under the conditions of Theorem 36.1 and the compatibility requirement, the direct plan satisfies

$$`C_u(c)\leq C_w(a)+C_z(b).`

*Proof.* Lift $`c` to a charge on triples by ignoring $`j`. Multiply the compatibility inequality by each nonnegative mass $`T_{ijk}` and sum. Distribute the resulting upper bill over the two legs. Three evaluations now suffice.

For the direct charge, sum over $`j` first, pulling out $`c_{ik}` to obtain $`u_{ik}c_{ik}`. For the first leg, sum over $`k` first to obtain $`w_{ij}a_{ij}` by Theorem 36.1. For the second leg, move the $`i` sum past the $`j` and $`k` sums to the innermost position. It gives $`z_{jk}b_{jk}` by the other marginal identity. Summing each expression over its remaining two indices gives the respective bills, with the direct bill on the lower side.

*Lean.* directBill, firstBill, lastBill, triangle.
-/

def bill (n m l : Nat) (t d : Cube) :=
  total n (fun i => total m (fun j =>
    total l (fun k => t i j k * d i j k)))

theorem directBill (n m l : Nat) (q : Law)
    (w z c : Table) :
    bill n m l (link q w z) (fun i _ k => c i k) =
    cost n l (glue m q w z) c := by
  unfold bill cost glue
  apply totalEq
  intro i _
  rw [swapSum]
  simp only [totalMul]

theorem firstBill (v : Joins m l q r z) (e : Full m q)
    (n : Nat) (w a : Table) :
    bill n m l (link q w z) (fun i j _ => a i j) =
    cost n m w a := by
  apply totalEq
  intro i _
  apply totalEq
  intro j hj
  rw [totalMul, sumLast v e w i j hj]

theorem lastBill (h : Joins n m p q w) (e : Full m q)
    (l : Nat) (z b : Table) :
    bill n m l (link q w z) (fun _ j k => b j k) =
    cost m l z b := by
  unfold bill cost
  rw [swapSum]
  apply totalEq
  intro j hj
  rw [swapSum]
  apply totalEq
  intro k _
  rw [totalMul, sumFirst h e z j k hj]

def Triangle (n m l : Nat) (a b c : Table) :=
  ∀ i j k, i < n → j < m → k < l →
    c i k ≤ a i j + b j k

variable {a b : Table}

theorem triangle (h : Joins n m p q w)
    (v : Joins m l q r z) (e : Full m q)
    (d : Triangle n m l a b c) :
    cost n l (glue m q w z) c ≤
    cost n m w a + cost m l z b := by
  rw [← directBill, ← firstBill v e, ← lastBill h e]
  let t := link q w z
  have add :
      bill n m l t (fun i j k => a i j + b j k) =
      bill n m l t (fun i j _ => a i j) +
      bill n m l t (fun _ j k => b j k) := by
    simp only [bill, Rat.mul_add, totalAdd]
  rw [← add]
  apply totalLe
  intro i hi
  apply totalLe
  intro j hj
  apply totalLe
  intro k hk
  exact Rat.mul_le_mul_of_nonneg_left
    (d i j k hi hj hk) (linkPos h v e i j k hi hj hk)

/-!
## From transport cost to loss

Take a single plan for a moment. The rational vectors $`f` and $`g` give the loss of a fixed prediction rule on the two populations. Suppose a constant $`L` controls increases according to the direct comparison

$$`g_j-f_i\leq Lc_{ij}.`

A symmetric Lipschitz assumption would also control decreases. Keeping the direction explicit is useful in evaluation, where we might have a conservative bound only on the extra loss caused by a change. A proposed constant is a substantive assumption. In particular, the scale and meaning of a label mismatch must enter any justification of a bound on a supervised loss.

*Theorem 36.3.* If $`w` joins $`p` to $`q` and the displayed loss inequality holds for every active pair, then

$$`R_q(g)\leq R_p(f)+L C_w(c).`

*Proof.* For the table of scaled costs take the source potential $`-f_i` and the destination potential $`g_j`. The given inequalities are precisely dual feasibility. By weak duality, the sum of the two potential risks is at most the scaled bill. Pull the constant factor $`-1` out of the first risk and $`L` out of the bill. Moving the negative risk across the inequality gives the claim.

*Lean.* scaleRisk, scaleCost, transfer.
-/

theorem scaleRisk (n : Nat) (p f : Law) (s : Rat) :
    risk n p (fun i => f i * s) = risk n p f * s := by
  simp only [risk, ← Rat.mul_assoc, totalMul]

theorem scaleCost (n m : Nat) (w c : Table) (s : Rat) :
    cost n m w (fun i j => c i j * s) =
    cost n m w c * s := by
  simp only [cost, ← Rat.mul_assoc, totalMul]

def Rise (n m : Nat) (f g : Law) (c : Table) (s : Rat) :=
  ∀ i j, i < n → j < m → g j - f i ≤ c i j * s

variable {s : Rat}

theorem transfer (h : Joins n m p q w)
    (d : Rise n m f g c s) :
    risk m q g ≤ risk n p f + cost n m w c * s := by
  have x : Feasible n m (fun i j => c i j * s)
      (fun i => f i * (-1)) g := by
    intro i j hi hj
    have := d i j hi hj
    grind
  have y := weakDual h x
  rw [scaleCost, scaleRisk] at y
  grind

/-!
Sinha and coauthors study training and certification under a Wasserstein uncertainty model \[F-Shift\]. That setting raises further questions about sampling, optimization, and the relation between empirical risk and population risk. Here the populations and losses are finite inputs. Theorem 36.3 states a deterministic comparison conditional on the supplied relation between losses. It does not infer the relation from a sample, calculate a confidence level, or certify that tomorrow's observations belong to a proposed uncertainty set.

## Exercises

*Exercise 36.1.* Suppose the assumptions of Theorem 36.2 hold and loss increases between source and deployment sites are bounded by $`L` times their direct cost, with $`L\geq 0`. Give an upper bound for deployment risk using only source risk and the two leg bills. Is a loss vector on the middle sites required?

*Hint.* Apply the loss bound once, to a constructed plan.

*Solution 36.1.* Theorem 36.1 gives a direct plan from $`p` to $`r`. Apply Theorem 36.3 to this plan. Replace its cost by the sum of the two leg costs using Theorem 36.2, preserving the inequality because $`L` is nonnegative. The result is

$$`R_r(g)\leq R_p(f)+L(C_w(a)+C_z(b)).`

No middle loss vector occurs in the hypotheses or in the bound. The argument uses the middle marginal to construct the plan and its leg bills to control the cost of that plan.

*Lean.* throughMiddle.
-/

theorem throughMiddle (h : Joins n m p q w)
    (v : Joins m l q r z) (e : Full m q)
    (d : Triangle n m l a b c)
    (t : Rise n l f g c s) (hs : 0 ≤ s) :
    risk l r g ≤ risk n p f +
      (cost n m w a + cost m l z b) * s := by
  have x := transfer (glueJoins h v e) t
  have y := Rat.mul_le_mul_of_nonneg_right
    (triangle h v e d) hs
  grind

/-!
*Exercise 36.2.* A model selection procedure compares rules A and B. Their loss vectors are $`f,g` for A and $`u,v` for B, listed in source and target order. Assume $`g_j-f_i\leq Lc_{ij}` and $`u_i-v_j\leq Mc_{ij}`. Give a sufficient source margin to conclude that A has no larger target risk than B. Use one common plan.

*Hint.* For the second comparison keep the same direction of transport and negate the losses.

*Solution 36.2.* Applying the transfer theorem to A bounds its target risk by its source risk plus $`LC_w(c)`. For B apply the theorem with losses $`-u,-v`. Pulling out the negative signs gives the lower bound $`R_p(u)-MC_w(c)` for its target risk. Therefore it suffices that

$$`R_p(u)-R_p(f)\geq (L+M)C_w(c).`

Indeed, this places the upper bound for A below or at the lower bound for B. The direction of the second assumption is essential to this argument. Two upper bounds alone would leave the required lower comparison unaccounted for.

*Lean.* marginTransfer.
-/

theorem marginTransfer (h : Joins n m p q w)
    (aRise : Rise n m f g c s) (u v : Law) (t : Rat)
    (bFall : ∀ i j, i < n → j < m →
      u i - v j ≤ c i j * t)
    (margin : (s + t) * cost n m w c ≤
      risk n p u - risk n p f) :
    risk m q g ≤ risk m q v := by
  have d : Rise n m (fun i => u i * (-1))
      (fun j => v j * (-1)) c t := by
    intro i j hi hj
    have := bFall i j hi hj
    grind
  have x := transfer h aRise
  have y := transfer h d
  rw [scaleRisk, scaleRisk] at y
  rw [Rat.add_mul, Rat.mul_comm s, Rat.mul_comm t] at margin
  grind

end X13.Transport

/-!
# 37. Diversity in a regression ensemble
-/

namespace X13.Extension

open X13.Dynamics

/-!
A research team has stored predictions from many trained models on a common evaluation set. Rerunning each model is expensive. The team wants to retain a small committee whose predictions have low squared error. High individual scores are useful, but so is knowing which models make similar errors. How can one quantify the contribution of disagreement before paying for another evaluation?

In this application an atom $`x` is a vector of rational predictions, with one coordinate for each of $`d` measured cases. The target vector is $`y`. We measure error by $`D(x,y)=Q(x-y)` in the notation of Chapter 9. This is an empirical, unnormalized sum. The ensemble can mix predictions repeatedly, possibly reusing the same atom. Its members might have come from neural networks or linear learners. We place no assumption on how an atom was trained.

The ambiguity decomposition of Krogh and Vedelsby \[G-Amb\] motivates the first question. We ask how the average of the members' errors is related to the error of their average. We also want certificates that can be computed from the atoms alone. The next chapter will use this geometry to build committees by sequential selection.

## A tree of mixtures

An ensemble is a finite binary tree. A leaf holds a vector. An internal node holds a number $`t` and represents the blend

$$`b_t(x,z)=x+t(z-x)`

of its two child predictions. Call the resulting prediction $`p_E` for tree $`E`. For a scalar measurement $`f` of individual members let $`A_E f` use the same tree, combining the two child values with weights $`1-t` and $`t`. A tree is legal for a dictionary $`C` when every leaf belongs to $`C` and every internal weight lies in $`[0,1]`. We keep this as a predicate so that the algebraic identities can also be tested on extrapolations.

The number of leaves counts all occurrences, including repeated members and zero-weight branches. It is a conservative measure of the cost of evaluating the displayed tree. We do not assume that the implementation deduplicates anything.
-/

inductive Mix where
  | atom (x : Vec)
  | join (t : Rat) (left right : Mix)

def blend (a : Rat) (x y : Vec) :=
  addV x (scale a (subV y x))

def center : Mix → Vec
  | .atom x => x
  | .join a e f => blend a (center e) (center f)

def avg (f : Vec → Rat) : Mix → Rat
  | .atom x => f x
  | .join a l r => (1-a)*avg f l + a*avg f r

def legal (C : Vec → Prop) : Mix → Prop
  | .atom x => C x
  | .join a l r =>
    0 ≤ a ∧ a ≤ 1 ∧ legal C l ∧ legal C r

def leaves : Mix → Nat
  | .atom _ => 1
  | .join _ l r => leaves l + leaves r

variable (d : Nat) (x y z : Vec) (a b : Rat)
variable (e : Mix) (C : Vec → Prop)

/-!
*Lemma 37.1.* For all rational $`t`,

$$`\begin{aligned} D(b_t(x,z),y)&=(1-t)D(x,y)+tD(z,y)\\ &\quad-t(1-t)D(z,x). \end{aligned}`

The score against any fixed vector follows the same blend of the two original scores, without a quadratic correction.

*Proof.* Use Exercise 9.2 for a move in direction $`z-x`. Its contribution to the old loss is

$$`2t\langle z-x,x-y\rangle+t^2D(z,x).`

At unit step this change is $`D(z,y)-D(x,y)`. Subtract $`t` times the unit-step change from the actual change. The linear terms cancel and the quadratic remainder gives the displayed correction. For a score, apply linearity directly to the blend.

*Lean.* blendMove, blendOne, blendLoss, blendScore.
-/

theorem blendMove :
    dist d (blend a x z) y = dist d x y +
    2*a*dot d (subV z x) (subV x y) +
    a*a*dist d z x := by
  unfold blend
  rw [moveDistance, dotSwap d (subV z x), dotSub]
  rfl

theorem blendOne : blend 1 x z = z := by
  funext i
  unfold blend addV scale subV
  grind

theorem blendLoss :
    dist d (blend a x z) y =
    (1-a)*dist d x y + a*dist d z y -
    a*(1-a)*dist d z x := by
  have h := blendMove d x y z 1
  rw [blendOne] at h
  have hh := congrArg (fun q => a*q) h
  rw [blendMove]
  grind

theorem blendScore :
    dot d (blend a x z) y =
    (1-a)*dot d x y + a*dot d z y := by
  unfold blend
  rw [dotAdd, dotScale, dotSub]
  grind

/-!
## Accounting for disagreement

Define the spread $`V_E` recursively. It is zero on a leaf. At a join take the weighted mean of the two child spreads and add $`t(1-t)` times the squared distance between their predictions. This computation never reads a label.

*Theorem 37.2.* For every tree and response vector,

$$`A_E D(\cdot,y)=D(p_E,y)+V_E .`

In particular $`V_E=A_E D(\cdot,p_E)`. For a legal tree $`V_E\ge0`, so the error of the mixture is at most the average member error.

*Proof.* The leaf identity follows from zero spread. At a join substitute the two child identities into the weighted mean. By Lemma 37.1 the weighted child errors equal the error of the new prediction plus the cost of disagreement between the two child predictions. Together with the inherited child spreads this is exactly the recursion for $`V_E`. Take $`y=p_E` and use zero self-distance for the second identity. Finally all terms of the spread recursion are nonnegative under the weight restrictions, by induction. This gives the comparison.

*Lean.* averageError, selfDistance, spreadCenter, spreadPos, committeeBound.
-/

def spread (d : Nat) : Mix → Rat
  | .atom _ => 0
  | .join a l r =>
    (1-a)*spread d l + a*spread d r +
    a*(1-a)*dist d (center r) (center l)

theorem averageError :
    avg (fun v => dist d v y) e =
    dist d (center e) y + spread d e := by
  induction e with
  | atom v => simp only [avg, center, spread]; grind
  | join t l r hl hr =>
    rw [avg, hl, hr, center, blendLoss, spread]
    grind

theorem selfDistance : dist d x x = 0 := by
  unfold dist
  rw [sqSub]
  unfold sq
  grind

theorem spreadCenter :
    avg (fun v => dist d v (center e)) e = spread d e := by
  rw [averageError, selfDistance]
  grind

theorem spreadPos (h : legal C e) : 0 ≤ spread d e := by
  induction e with
  | atom x => simp [spread]
  | join t l r hl hr =>
    obtain ⟨ha, hb, hu, hv⟩ := h
    have hc : 0 ≤ 1-t := by grind
    have h1 := Rat.mul_nonneg hc (hl hu)
    have h2 := Rat.mul_nonneg ha (hr hv)
    have hp : 0 ≤ dist d (center r) (center l) :=
      sqPos _ _
    have h3 := Rat.mul_nonneg (Rat.mul_nonneg ha hc) hp
    rw [spread]
    grind

theorem committeeBound (h : legal C e) :
    dist d (center e) y ≤ avg (fun v => dist d v y) e := by
  rw [averageError]
  have := spreadPos d e C h
  grind

/-!
## Passing a dictionary test to a mixture

*Proposition 37.3.* Suppose $`E` is legal for $`C`. If each member of $`C` has pairing at least $`a` against a fixed vector $`y`, so does $`p_E`. If each member has squared distance at most $`b` from $`y`, so does $`p_E`.

*Proof.* At a leaf use its dictionary membership. The score at a join is a convex combination by Lemma 37.1. Multiplying the two lower bounds by the nonnegative weights and adding preserves the common lower bound. For squared distances, the same arithmetic preserves an upper bound on the weighted average of the member errors. Apply Theorem 37.2 to bound the error at the center by that average.

*Lean.* floorScore, ceilingAvg, ceilingDistance.
-/

theorem floorScore (h : legal C e)
    (hh : ∀ v, C v → a ≤ dot d v y) :
    a ≤ dot d (center e) y := by
  induction e with
  | atom v => exact hh v h
  | join t l r hl hr =>
    obtain ⟨ha, hb, hu, hv⟩ := h
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (hl hu) (show 0 ≤ 1-t by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left (hr hv) ha
    rw [center, blendScore]
    grind

theorem ceilingAvg (f : Vec → Rat) (h : legal C e)
    (hh : ∀ v, C v → f v ≤ b) : avg f e ≤ b := by
  induction e with
  | atom v => exact hh v h
  | join t l r hl hr =>
    obtain ⟨ha, hb, hu, hv⟩ := h
    have h1 := Rat.mul_le_mul_of_nonneg_left
      (hl hu) (show 0 ≤ 1-t by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left (hr hv) ha
    rw [avg]
    grind

theorem ceilingDistance (h : legal C e)
    (hh : ∀ v, C v → dist d v y ≤ b) :
    dist d (center e) y ≤ b := by
  have hc := committeeBound d y e C h
  have hb := ceilingAvg b e C (fun v => dist d v y) h hh
  grind

/-!
*Figure 37. Prediction, mixture and target.*

Two predictions and their equally weighted mixture lie on one axis. The target is marked separately. Compare disagreement within the ensemble with the error relative to the target.

## Exercises

*Exercise 37.1.* A collaborator has only a matrix of pairwise squared distances between predictions. Show how to recover the spread from it and the weights alone, with repeated atoms allowed. Treat the two selections of members as independent applications of the same averaging operation.

*Hint.* Hold the outer member fixed and use it as the response in Theorem 37.2.

*Solution 37.1.* For fixed $`x` the inner average of $`D(v,x)` is $`D(p_E,x)+V_E`. Swap the arguments of the squared distance. Averaging once more gives $`V_E+V_E` because a common additive constant passes unchanged through the tree. Thus the double average of the distance matrix equals twice the spread. There is no need to remove the diagonal. Repeated or identical predictions have zero mutual contribution. The identity is algebraic and survives even if the weights cease to be probabilities.

*Lean.* symmetricD, avgOffset, doubleAverage.
-/

theorem symmetricD : dist d x y = dist d y x := by
  unfold dist
  rw [sqSub, sqSub, dotSwap]
  grind

theorem avgOffset (f : Vec → Rat) :
    avg (fun v => f v + b) e = avg f e + b := by
  induction e with
  | atom v => rfl
  | join t l r hl hr =>
    rw [avg, avg, hl, hr]
    grind

theorem doubleAverage :
    avg (fun u => avg (fun v => dist d v u) e) e =
      2*spread d e := by
  have he : (fun u => avg (fun v => dist d v u) e) =
      (fun u => dist d u (center e) + spread d e) := by
    funext u
    rw [averageError, symmetricD]
  rw [he, avgOffset (spread d e) e
    (fun u => dist d u (center e)), spreadCenter]
  grind

/-!
*Exercise 37.2.* Suppose all pairwise squared distances in a dictionary are at most $`B`. Give an upper bound for the spread of every legal committee. Then explain why the weight condition matters by producing a one-coordinate extrapolation with negative spread.

*Hint.* Apply the averaging bound at each level of the double average. For the second task take two different predictions with a weight greater than one.

*Solution 37.2.* For a fixed dictionary member the inner average is at most $`B`. Averaging this bound over the outer member still gives at most $`B`. Exercise 37.1 yields $`2V_E\le B`. For a failure of positivity take the predictions zero and one and use weight two on the second. The two leaf spreads vanish and the squared separation is one. The recursion gives $`V_E=2(1-2)=-2`. Thus one cannot treat the disagreement term as a guaranteed reduction outside the convex regime.

*Lean.* spreadCeiling, negativeSpread.
-/

theorem spreadCeiling (h : legal C e)
    (hh : ∀ v, C v → ∀ u, C u → dist d v u ≤ b) :
    2 * spread d e ≤ b := by
  rw [← doubleAverage]
  apply ceilingAvg b e C _ h
  intro u hu
  apply ceilingAvg b e C _ h
  exact fun v hv => hh v hv u hu

theorem negativeSpread :
    spread 1 (.join 2 (.atom zeroV) (.atom ones)) =
      -2 := by
  simp only [spread, center, dist, sq, dot,
    subV, zeroV, ones]
  grind

/-!
# 38. A small committee by conditional gradients

We now face a resource constraint. The dictionary is large and the target committee should require few model evaluations. The benchmark is the squared error of an arbitrary legal tree from Chapter 37, perhaps enormous. We will build a sequence of committees by asking one linear optimization question per round. The training procedure may scan the full dictionary each time. Our budget concerns the size of the returned predictor.

This is a finite specialization of the conditional gradient method. The work of Jaggi \[G-FW\] places this approach in a broader setting of sparse optimization and duality gaps. Here the selection rule, schedule, committee and error certificate are all explicit. The dictionary has one distinguished seed $`x` and a finite list of additional predictions. Write $`C` for membership in this collection. Let $`y` be the response vector and set $`F(w)=D(w,y)`.

## A finite linear search

For a direction $`r` choose a dictionary member $`s` minimizing $`\langle s,r\rangle`. Our search first processes the tail of the list, using the seed as the default. Then it compares the head to this tentative winner, preferring the head on ties. At a committee with prediction $`w` the search direction will be $`r=w-y`. No knowledge of a best mixture is used.
-/

variable (xs : List Vec) (u w : Vec)

def pool (x : Vec) (xs : List Vec) (v : Vec) :=
  v = x ∨ v ∈ xs

def search (d : Nat) (z x : Vec) : List Vec → Vec
  | [] => x
  | v :: xs =>
    let s := search d z x xs
    if dot d v z ≤ dot d s z then v else s

/-!
*Lemma 38.1.* The search returns a member of the pool. Its score is at most that of the prediction of every legal tree over the pool.

*Proof.* With no additional elements the seed wins. Inductively the previous winner is a member of the smaller pool and beats or ties all its elements. The new winner is either this element or the new head, and its score is at most both of their scores. Thus the guarantee holds on the enlarged pool. Proposition 37.3 transfers this lower bound on scores from the atoms to any legal tree.

*Lean.* searchSpec, againstTree.
-/

theorem searchSpec :
    let s := search d z x xs
    pool x xs s ∧
      ∀ v, pool x xs v → dot d s z ≤ dot d v z := by
  induction xs with
  | nil =>
    simp [search, pool]
  | cons v xs ih =>
    dsimp only at ih
    simp only [search, pool, List.mem_cons] at *
    split <;> grind

theorem againstTree (h : legal (pool x xs) e) :
    dot d (search d z x xs) z ≤ dot d (center e) z :=
  floorScore _ _ _ _ _ h (searchSpec d x z xs).2

/-!
## One step, including the curvature cost

*Proposition 38.2.* Let $`u` be any comparison prediction and suppose

$$`\langle s,w-y\rangle\le\langle u,w-y\rangle.`

For $`t\ge0` and $`D(s,w)\le B` put $`w'=b_t(w,s)`. Then

$$`F(w')-F(u)\le(1-t)(F(w)-F(u))+t^2 B.`

*Proof.* The change in loss from $`w` to $`w'` equals

$$`2t\langle s-w,w-y\rangle+t^2D(s,w).`

Bound the linear score by that of $`u` after subtracting the score of $`w`. By the unit-step expansion toward $`u`,

$$`2\langle u-w,w-y\rangle =F(u)-F(w)-D(u,w).`

Drop the nonpositive last contribution after scaling by $`t`. The movement term costs at most $`t^2B` by assumption. Combine and subtract $`F(u)` on both sides.

*Lean.* unitComparison, oneRound.
-/

theorem unitComparison :
    2*(dot d u (subV w y) - dot d w (subV w y)) =
    dist d u y - dist d w y - dist d u w := by
  have hh := blendMove d w y u 1
  rw [blendOne, dotSub] at hh
  grind

theorem oneRound (ha : 0 ≤ a)
    (hs : dot d z (subV w y) ≤ dot d u (subV w y))
    (hb : dist d z w ≤ b) :
    dist d (blend a w z) y - dist d u y ≤
    (1-a)*(dist d w y - dist d u y) + a*a*b := by
  have hu := unitComparison d y u w
  have hn : 0 ≤ dist d u w := sqPos _ _
  have h : 2*(dot d z (subV w y) - dot d w (subV w y))
      ≤ dist d u y - dist d w y := by grind
  have he := Rat.mul_le_mul_of_nonneg_left h ha
  have hq := Rat.mul_le_mul_of_nonneg_left hb (squarePos a)
  rw [blendMove, dotSub]
  grind

/-!
## Building the tree

At round $`k` set $`t_k=2/(k+2)`. Start with the seed leaf. Given $`E_k` with prediction $`w_k`, join it to a new leaf holding the winner for direction $`w_k-y`, putting weight $`t_k` on this leaf. We retain the old tree even at the first step. Let $`B` be a nonnegative upper bound on pairwise squared distances in the pool.
-/

def weight (k : Nat) : Rat := 2 / ((k : Rat)+2)

def grow (d : Nat) (x y : Vec) (xs : List Vec) :
    Nat → Mix
  | 0 => .atom x
  | k+1 =>
    let e := grow d x y xs k
    let s := search d (subV (center e) y) x xs
    .join (weight k) e (.atom s)

def boundedPool (d : Nat) (x : Vec) (xs : List Vec)
    (b : Rat) :=
  ∀ p, pool x xs p → ∀ q, pool x xs q → dist d p q ≤ b

/-!
*Lemma 38.3.* The tree after $`k` rounds is legal and has exactly $`k+1` leaf occurrences. Under the pool bound its prediction is at squared distance at most $`B` from the next winning atom.

*Proof.* Each weight lies between zero and one because $`k+2` is positive and at least two. Start with one legal seed. Each join uses a legal weight and adds exactly one dictionary member by Lemma 38.1. This gives the assertions about the tree by induction. Every member is within the distance bound of the next winner, so Proposition 37.3 gives the same bound at the current mixture.

*Lean.* weightLaw, weightRange, growthLegal, sizeBudget, winnerCost.
-/

theorem weightLaw (k : Nat) :
    weight k * ((k : Rat)+2) = 2 := by
  have hn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  exact Rat.div_mul_cancel (by grind)

theorem weightRange (k : Nat) :
    0 ≤ weight k ∧ weight k ≤ 1 := by
  have hn : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  have hp : 0 < (k : Rat)+2 := by grind
  have hw := weightLaw k
  constructor
  · apply Rat.le_of_mul_le_mul_left _ hp
    grind
  · apply Rat.le_of_mul_le_mul_left _ hp
    grind

theorem growthLegal (k : Nat) :
    legal (pool x xs) (grow d x y xs k) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    exact ⟨(weightRange k).1, (weightRange k).2,
      ih, (searchSpec _ _ _ _).1⟩

theorem sizeBudget (k : Nat) :
    leaves (grow d x y xs k) = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [grow, leaves, ih]

theorem winnerCost (h : boundedPool d x xs b)
    (hl : legal (pool x xs) e) :
    dist d (search d z x xs) (center e) ≤ b := by
  rw [symmetricD]
  apply ceilingDistance _ _ _ _ _ hl
  exact fun v hv => h v hv _ (searchSpec _ _ _ _).1

/-!
## A certificate after a prescribed budget

*Theorem 38.4.* For $`B\ge0` bounding the pool as above, any legal comparison tree with prediction $`u`, and every $`k>0`,

$$`(k+1)(F(w_k)-F(u))\le 4B.`

*Proof.* Denote the loss difference by $`h_k`. Lemmas 38.1 and 38.3 give the two inequalities needed in Proposition 38.2. With the scheduled step $`t` it follows that

$$`h_{k+1}\le (1-t)h_k+t^2B.`

We strengthen the claim to $`k(k+1)h_k\le4kB`. This starts at zero regardless of the seed loss. Multiply the recurrence by $`(k+1)(k+2)`. Since $`t(k+2)=2`, the coefficient of $`h_k` becomes $`k(k+1)`. The coefficient of $`B` becomes $`2t(k+1)=4-2t\le4`. Hence the new upper bound is $`4kB+4B`, as required. For $`k>0` cancel the positive common factor.

The argument compares against each legal tree directly. It needs no representation theorem describing a minimizer over the convex hull. Its error is on the supplied evaluation cases. A separate analysis would be needed if committee selection and performance reporting reuse the same labels and the intended endpoint is population error.

*Lean.* progressRound, inductionStep, scaledError, sparseRate.
-/

theorem progressRound (k : Nat)
    (h : boundedPool d x xs b) (hl : legal (pool x xs) e) :
    let f := fun i => dist d (center (grow d x y xs i)) y
      - dist d (center e) y
    f (k+1) ≤ (1-weight k)*f k + weight k*weight k*b := by
  let r := subV (center (grow d x y xs k)) y
  have hs := againstTree d x r e xs hl
  have hc := winnerCost d x r b _ xs h
    (growthLegal d x y xs k)
  exact oneRound _ _ _ _ _ _ _ (weightRange k).1 hs hc

theorem inductionStep (p q n : Rat) (hn : 0 ≤ n)
    (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : a*(n+2) = 2)
    (hp : n*(n+1)*p ≤ 4*n*b)
    (hq : q ≤ (1-a)*p + a*a*b) :
    (n+1)*(n+2)*q ≤ 4*(n+1)*b := by
  have hm : 0 ≤ (n+1)*(n+2) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h := Rat.mul_le_mul_of_nonneg_left hq hm
  have h1 := congrArg (fun v => v*(n+1)*p) hw
  have h2 := congrArg (fun v => v*a*(n+1)*b) hw
  have h3 := congrArg (fun v => v*2*b) hw
  have h4 := Rat.mul_nonneg ha hb
  grind

theorem scaledError (k : Nat) (hb : 0 ≤ b)
    (h : boundedPool d x xs b) (hl : legal (pool x xs) e) :
    (k : Rat)*((k : Rat)+1)*
      (dist d (center (grow d x y xs k)) y -
       dist d (center e) y) ≤ 4*(k : Rat)*b := by
  induction k with
  | zero => grind
  | succ k ih =>
    have hp := progressRound d x y b e xs k h hl
    have hn := inductionStep _ _ _ _ _ Rat.natCast_nonneg
      hb (weightRange k).1 (weightLaw k) ih hp
    grind

theorem sparseRate (k : Nat) (hk : 0 < k) (hb : 0 ≤ b)
    (h : boundedPool d x xs b) (hl : legal (pool x xs) e) :
    ((k : Rat)+1)*(dist d (center (grow d x y xs k)) y -
      dist d (center e) y) ≤ 4*b := by
  have hs := scaledError d x y b e xs k hb h hl
  have hp : 0 < (k : Rat) := by
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 hk)
    | succ n =>
      have hn : 0 ≤ (n : Rat) := Rat.natCast_nonneg
      grind
  apply Rat.le_of_mul_le_mul_left _ hp
  grind

/-!
## Exercises

*Exercise 38.1.* Before expanding the committee, use the newly selected atom $`s` to certify the current loss gap against any legal mixture. Give a stopping test that can avoid a further join. Do not use the diameter bound.

*Hint.* The winner's score is a lower bound. Use it in the unit-step comparison before dropping the squared distance term.

*Solution 38.1.* At the current prediction $`w` form

$$`g=2\langle w-s,w-y\rangle .`

The score comparison against $`u` implies $`F(w)-F(u)+D(u,w)\le g`. If $`g\le0`, dropping the nonnegative distance certifies that $`F(w)\le F(u)` for every legal comparison. More generally $`g` itself bounds the excess without choosing a round count. The initial search still has to be performed to get this certificate.

*Lean.* gapCertificate, stopSearch.
-/

theorem gapCertificate (h : legal (pool x xs) e) :
    let r := subV w y
    let s := search d r x xs
    dist d w y - dist d (center e) y + dist d (center e) w
      ≤ 2*dot d (subV w s) r := by
  have hh := againstTree d x (subV w y) e xs h
  have hu := unitComparison d y (center e) w
  dsimp only
  rw [dotSub]
  grind

theorem stopSearch (h : legal (pool x xs) e)
    (hs : 2*dot d (subV w (search d (subV w y) x xs))
      (subV w y) ≤ 0) :
    dist d w y ≤ dist d (center e) y := by
  have hg := gapCertificate d x y e xs w h
  have hn : 0 ≤ dist d (center e) w := sqPos _ _
  grind

/-!
*Exercise 38.2.* A faster search returns a vector $`s` whose score may exceed that of a legal comparator $`u` by at most $`\eta`. Derive the altered one-step recurrence. Is the penalty multiplied by $`t` or $`t^2`?

*Hint.* Trace the dependence on the selected score before bounding the squared distance of the selected vector from the current one.

*Solution 38.2.* The score enters the linear term of the expansion with coefficient $`2t`. Bounding the new score by the comparison score plus $`\eta` therefore increases the upper bound in Proposition 38.2 by $`2t\eta`. The same curvature charge $`t^2B` remains available if the chosen vector still satisfies $`D(s,w)\le B`. The two terms have different dependence on the schedule. In particular a tolerance used for the search should be assessed separately from the budget for the quadratic cost.

*Lean.* approximateRound.
-/

theorem approximateRound (q : Rat) (ha : 0 ≤ a)
    (hs : dot d z (subV w y) ≤ dot d u (subV w y) + q)
    (hb : dist d z w ≤ b) :
    dist d (blend a w z) y - dist d u y ≤
    (1-a)*(dist d w y - dist d u y) + a*a*b + 2*a*q := by
  have hu := unitComparison d y u w
  have hn : 0 ≤ dist d u w := sqPos _ _
  have h : 2*(dot d z (subV w y) - dot d w (subV w y))
      ≤ dist d u y - dist d w y + 2*q := by grind
  have he := Rat.mul_le_mul_of_nonneg_left h ha
  have hq := Rat.mul_le_mul_of_nonneg_left hb (squarePos a)
  rw [blendMove, dotSub]
  grind

/-!
*Exercise 38.3.* The implementation stores the seed as an ordinary leaf. A reviewer argues that this overstates the cost at the first round because the old prediction carries no weight. Check the claim directly. Which quantities have already been computed when one is free to discard this branch?

*Hint.* Separate the use of the seed in selecting the winner from its use as a weighted member of the resulting tree.

*Solution 38.3.* At $`k=0` the schedule satisfies $`2t_0=2`, hence $`t_0=1`. The prediction of the new tree is exactly the winning leaf by the unit blend law. Its stored leaf count is nevertheless two. The winner depends on a search against the residual $`x-y`, where $`x` is the seed. Thus the statement justifies discarding the seed branch after selection, with the winner already known. It does not justify skipping the seed when forming the search direction. This distinction is useful when converting a training trace into a smaller prediction routine.

*Lean.* firstWinner.
-/

theorem firstWinner :
    center (grow d x y xs 1) =
      search d (subV x y) x xs ∧
    leaves (grow d x y xs 1) = 2 := by
  have hh := weightLaw 0
  have ht : weight 0 = 1 := by grind
  constructor
  · simp only [grow, center, ht, blendOne]
  · exact sizeBudget d x y xs 1

end X13.Extension

/-!
# Research seminar

The following investigations start from checked statements and deliberately change their specifications. Each is a proposal for a research seminar. None presumes a new theorem or asserts that a question is open in the literature. The preprints in the reading notes offer points of comparison. Read the definitions in the relevant paper before trying to compare bounds.

## Who chooses the order?

A technician can give a learner all the test cases in advance, while withholding both their labels and the order of presentation. This is a useful intermediate setting between a fixed examination paper and a live adversary. Hanneke and Shaeiri \[D-Order\] investigate adversarial ordering when the instance collection is known. Start with the complete trees of Chapters 7 and 8 and locate the exact line in the construction at which a question may be reused.

In a first implementation give every occurrence a serial number. The adversary must remove a serial number on each round. A state now records both the remaining occurrences and the surviving rules. Choose whether two serial numbers carrying the same case must have equal labels and encode that choice in the definition of realizability. Treat an impossible history separately from an exhausted history.

For a pilot study enumerate all binary families on three labeled cases. Record the minimax value for three protocols. In one, the learner fixes the order. In another, the order is announced by the adversary before play. In the last, the adversary chooses the next unused occurrence after each answer. Store the strategies behind the numbers. Two games may have the same value on a small instance for quite different reasons.

A formal submission should define the legal moves before introducing a recursive value function. Prove a statement for each direction of optimality, identifying which participant has a strategy and which choices are universal. If the computations suggest a separation, submit a small table of rules and replay both strategies on it. If they suggest equality, challenge the observation with repeated cases and a larger horizon. Distinguish a finite experiment from a claim about growth in the horizon.

## Which graph feature did the classifier use?

Chapter 22 gives a concrete way to investigate a failure of ordinary vertex updates. Reset both encoders to the same constant feature. Give one access to a reference vertex. A second experiment could supply a local count of selected motifs instead. Luo and Virtema \[D-Template\] develop a framework based on graph templates and logic. Use their definitions to identify a specific template, and spell out exactly how the chosen model treats vertex repetitions and ordering.

Define three interfaces for the experiment. The first takes a bag of incoming features. The second adds a value computed on a fixed rooted template. The third takes a pair of vertices. Give all of them the same graph-level test and the same feature alphabet initially. Report intermediate colors as well as class predictions. A training run that fails to exploit a distinguishing signal and a proof that the signal is unavailable would answer different questions.

For each chosen template prepare a pair of local witnesses, one where the template is present and one where it is absent. Before looking for a separation, try to break the implementation under a relabeling. Reverse the order of every neighborhood list, duplicate an occurrence where the representation permits it and compare outputs after undoing the relabeling. A duplicate is a diagnostic for the specification of a bag. Treat it separately from a permutation.

A strong final report would give an explicit invariance lemma for the new interface and either a verified separation or an explicit decoder on a stated class of graphs. Record whether a single decoder must work at every graph size and whether the message dimension can vary with depth. Those choices affect what a comparison to uniform expressivity means.

## A query that arrives after eviction

The residual identity of Chapter 26 is local to a fixed query. Suppose a system must discard entries before learning which of several queries will arrive. It has a finite log of old queries, a small space budget for a summary, and a proposed set of surviving keys. What evidence could support the decision for a new query?

Start with a rational table of unnormalized weights. Use rows for queries and columns for tokens. Give each column a value shared across all rows. Write down a candidate subset, the two masses and the residual for each row. Decide in advance how the evaluation handles a row whose kept mass is zero. Report the maximum discrepancy as well as the mean and the number of undefined requests under the interface contract.

Compare three policies under the same size budget. Use the most recent columns, the largest column totals on training rows, and a subset chosen by enumerating the worst retained error on those rows. Now add a query concentrating on a token rarely used before. In every case record what the policy knew when it chose its subset. A table containing the weights of every possible future query is a particularly powerful form of information.

The computational question is separate from the error certificate. Haverbeck and collaborators \[D-Approx\] study uniform approximation of softmax attention under explicit computational assumptions. Compare their input representation and cost model with the cost of reading the table in this pilot. Identify whether constructing a proposed certificate would already require a full pass over the missing information. State any new efficiency goal in terms of both preprocessing and work per query.

## What did the proof generator solve?

Imagine evaluating a proof assistant twice on the same mathematical problem. In the first run it gets a complete library of definitions and the exact target type. In the second it gets the intended definitions in ordinary language, a small formal library and a human-audited target. Arnal and collaborators \[D-Formal\] study formalization in the presence of missing supporting infrastructure. Chapters 29–32 give a smaller laboratory in which to vary what the generator can see.

Prepare a database and a list of goals. Retain a proof tree for each positive instance and an explicit interpretation refuting each negative one. Keep these witnesses apart from the inputs to the ranker. Split tasks by families of rules as well as by individual goals. The second split tests whether a retrieved pattern can be reused when some familiar premises are absent.

Give the ranker three budgets. Limit the number of retrieved rules, the depth available to the prover and the number of candidate trees sent to the checker. Record each of these independently. For a failed task compare a search using the retrieved theory with a search using the complete theory at the same depth. Repeat after increasing depth. Do not infer nonentailment merely from a timeout.

An especially informative error analysis concerns accepted answers to unintended questions. Choose a few goals, change a quantifier or reverse one implication, and ask a separate reader to judge whether the new statement is faithful to the original description. Keep the two goal files and both judgments. A proof checker can help keep this study honest about validity while leaving the semantic comparison visible.

For a final report choose a sampling protocol before computing an aggregate score. Keep the ranked-prefix outcome and the fixed-pool statistic in separate columns. Publish the verifier version, the candidate order, the precise split and enough data to reproduce the result. A useful negative result is a fully replayable case where increasing one budget leaves a different bottleneck untouched.

## Review protocol

Exchange projects with another group. Ask the reviewers to locate the mathematical claim, the Lean declaration, the algorithm and the evidence. If the algorithm uses information unavailable in the proposed deployment, change the interface and rerun the evaluation. If a claimed counterexample depends on the order of an unordered input, inspect the representation before interpreting the result. For a theorem, have the reviewers explain the statement without reading the proof. Differences between that explanation and the intended claim are worth resolving before optimizing a single tactic.

# Source guide

\[A-Sauer\] N. Sauer. On the density of families of sets. Journal of Combinatorial Theory A 13 (1972), 145–147. [Source](https://doi.org/10.1016/0097-3165(72)90019-2)

\[A-MR\] Shay Moran and Cyrus Rashtchian. Shattered Sets and the Hilbert Function. Section 2.4, Theorem 2.6. [Source](https://arxiv.org/abs/1511.08245)

\[A-Shift\] Shay Moran. Shattering-Extremal Systems. Section 4.4, Down-Shifting. [Source](https://arxiv.org/abs/1211.2980)

\[A-Lit\] Nick Littlestone. Learning Quickly When Irrelevant Attributes Abound: A New Linear-threshold Algorithm. Machine Learning 2 (1988), Theorems 1 and 3 and Definition 2. [Source](https://ai.stanford.edu/~pabbeel/depth_qual/littlestone1988.pdf)

\[B-Per\] M. Mohri and A. Rostamizadeh. Perceptron Mistake Bounds. Section 2. [Source](https://arxiv.org/abs/1305.0208)

\[B-OG\] M. Zinkevich. Online Convex Programming and Generalized Infinitesimal Gradient Ascent. ICML 2003. [Source](https://web.stanford.edu/class/cs369/files/Zinkevich-GradDescent-ICML03.pdf)

\[B-LS\] S. Boyd and L. Vandenberghe. Introduction to Applied Linear Algebra – Vectors, Matrices, and Least Squares. Cambridge University Press, 2018, Chapter 12. [Source](https://web.stanford.edu/~boyd/vmls/)

\[B-GD\] Y. Drori and M. Teboulle. Performance of First-Order Methods for Smooth Convex Minimization. A Novel Approach. Mathematical Programming 145 (2014), 451–482. [Source](https://arxiv.org/abs/1206.3209)

\[B-Stab\] O. Bousquet and A. Elisseeff. Stability and Generalization. Journal of Machine Learning Research 2 (2002), 499–526. [Source](https://www.jmlr.org/papers/v2/bousquet02a.html)

\[B-Rep\] B. Schölkopf, R. Herbrich and A. J. Smola. A Generalized Representer Theorem. COLT 2001, 416–426. [Source](https://doi.org/10.1007/3-540-44581-1_27)

\[B-IB\] S. Gunasekar, J. Lee, D. Soudry and N. Srebro. Characterizing Implicit Bias in Terms of Optimization Geometry. PMLR 80 (2018), 1832–1841. [Source](https://proceedings.mlr.press/v80/gunasekar18a.html)

\[C-MP\] J. Gilmer, S. S. Schoenholz, P. F. Riley, O. Vinyals and G. E. Dahl. Neural Message Passing for Quantum Chemistry. §2, equations (1)–(3). [Source](https://arxiv.org/abs/1704.01212)

\[C-DS\] M. Zaheer, S. Kottur, S. Ravanbakhsh, B. Póczos, R. Salakhutdinov and A. Smola. Deep Sets. §2, Theorem 2 and Lemma 3. [Source](https://arxiv.org/abs/1703.06114)

\[C-Xu\] K. Xu, W. Hu, J. Leskovec and S. Jegelka. How Powerful Are Graph Neural Networks? §§3–5, Lemma 2 and Theorem 3. [Source](https://arxiv.org/abs/1810.00826)

\[C-WL\] C. Morris, M. Ritzert, M. Fey, W. L. Hamilton, J. E. Lenssen, G. Rattan and M. Grohe. Weisfeiler and Leman Go Neural. Higher-order Graph Neural Networks. Theorems 1 and 2. [Source](https://arxiv.org/abs/1810.02244)

\[C-Count\] Z. Chen, L. Chen, S. Villar and J. Bruna. Can Graph Neural Networks Count Substructures? §3, Theorem 3.3 and Corollary 3.4. [Source](https://arxiv.org/abs/2002.04025)

\[C-Stab\] L. Ruiz, F. Gama and A. Ribeiro. Graph Neural Networks. Architectures, Stability and Transferability. Theorems 1 and 2 on relative perturbations. [Source](https://arxiv.org/abs/2008.01767)

\[C-Smooth\] Q. Li, Z. Han and X.-M. Wu. Deeper Insights into Graph Convolutional Networks for Semi-Supervised Learning. Laplacian smoothing, Theorem 1. [Source](https://arxiv.org/abs/1801.07606)

\[D-Attention\] A. Vaswani et al. Attention Is All You Need. §3.2, attention functions and heads. [Source](https://arxiv.org/abs/1706.03762)

\[D-Memory\] M. N. Rabe and C. Staats. Self-attention Does Not Need $`O(n^2)` Memory. Single-query algorithm and extension to multiple queries. [Source](https://arxiv.org/abs/2112.05682)

\[D-Flash\] T. Dao et al. FlashAttention. Fast and Memory-Efficient Exact Attention with IO-Awareness. Algorithm 1. [Source](https://arxiv.org/abs/2205.14135)

\[D-Cache\] Z. Zhang et al. H2O. Heavy-Hitter Oracle for Efficient Generative Inference of Large Language Models. Cache eviction policy. [Source](https://arxiv.org/abs/2306.14048)

\[D-Position\] N. F. Liu et al. Lost in the Middle. How Language Models Use Long Contexts. Key-value retrieval experiments. [Source](https://arxiv.org/abs/2307.03172)

\[D-Recall\] D. Okpekpe and A. Orvieto. Revisiting Associative Recall in Modern Recurrent Models. Task definitions and memory comparisons. [Source](https://arxiv.org/abs/2508.19029)

\[D-Context\] J. von Oswald et al. Transformers Learn In-Context by Gradient Descent. Linear attention construction. [Source](https://arxiv.org/abs/2212.07677)

\[D-Dojo\] K. Yang et al. LeanDojo. Theorem Proving with Retrieval-Augmented Language Models. Premise selection and benchmark design. [Source](https://arxiv.org/abs/2306.15626)

\[D-Process\] H. Lightman et al. Let’s Verify Step by Step. Process and outcome supervision. [Source](https://arxiv.org/abs/2305.20050)

\[D-Synthesis\] A. Solar-Lezama et al. Combinatorial Sketching for Finite Programs. Counterexample-guided inductive synthesis. [Source](https://people.csail.mit.edu/asolar/papers/Solar-LezamaTBSS06.pdf)

\[D-Code\] M. Chen et al. Evaluating Large Language Models Trained on Code. §2.1, estimating success from samples. [Source](https://arxiv.org/abs/2107.03374)

\[D-Prover\] Y. Lin et al. Goedel-Prover-V2. Scaling Formal Theorem Proving with Scaffolded Data Synthesis and Self-Correction. Evaluation at multiple sampling budgets. [Source](https://arxiv.org/abs/2508.03613)

\[D-Order\] S. Hanneke and A. Shaeiri. A Theory of Adversary-Directed Online Learning. Instance order and the realizable model. Preprint, 2026. [Source](https://arxiv.org/abs/2612.00319)

\[D-Template\] H. Luo and J. Virtema. Unifying Approach to Uniform Expressivity of Graph Neural Networks. Template networks and their associated logic. Preprint, 2026. [Source](https://arxiv.org/abs/2602.18409)

\[D-Approx\] L. Haverbeck et al. Efficiently Approximating Attention Is Hard. Uniform approximation and computational assumptions. Preprint, 2026. [Source](https://arxiv.org/abs/2609.37261)

\[D-Formal\] C. Arnal et al. AutoformBench. A Lean Formalization Benchmark for Advanced Mathematics. Design of formalization tasks. Preprint, 2026. [Source](https://arxiv.org/abs/2611.33165)

\[E-Occam\] Anselm Blumer, Andrzej Ehrenfeucht, David Haussler and Manfred K. Warmuth. Occam's Razor. Information Processing Letters 24 (1987), 377–380. [Source](https://doi.org/10.1016/0020-0190(87)90114-1)

\[E-Hold\] Cynthia Dwork, Vitaly Feldman, Moritz Hardt, Toniann Pitassi, Omer Reingold and Aaron Roth. Generalization in Adaptive Data Analysis and Holdout Reuse. Introduction, arXiv version 2 (2015). [Source](https://arxiv.org/abs/1506.02629v2)

\[F-OT\] Gabriel Peyré and Marco Cuturi. Computational Optimal Transport. Sections 2.3–2.5, especially Propositions 2.2 and 2.4. [Source](https://arxiv.org/html/1803.00567v4)

\[F-Labels\] Charlie Frogner, Chiyuan Zhang, Hossein Mobahi, Mauricio Araya-Polo and Tomaso Poggio. Learning with a Wasserstein Loss. Abstract and multilabel learning problem. [Source](https://arxiv.org/abs/1506.05439)

\[F-Shift\] Aman Sinha, Hongseok Namkoong, Riccardo Volpi and John Duchi. Certifying Some Distributional Robustness with Principled Adversarial Training. Abstract and distributionally robust optimization formulation. [Source](https://arxiv.org/abs/1710.10571)

\[G-Amb\] A. Krogh and J. Vedelsby. Neural Network Ensembles, Cross Validation, and Active Learning. Advances in Neural Information Processing Systems 7, 1994. [Source](https://papers.nips.cc/paper_files/paper/1994/hash/b8c37e33defde51cf91e1e03e51657da-Abstract.html)

\[G-FW\] M. Jaggi. Revisiting Frank-Wolfe. Projection-Free Sparse Convex Optimization. PMLR 28(1), 427–435, 2013. [Source](https://proceedings.mlr.press/v28/jaggi13.html)

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

abstention · 34.1, 34.2

acceptance test · 29.1

accumulated charge · 11.2, 11.3

adaptive proposals · 34.3, 34.4

adjoint identity · 12.1, 15.1

admissible step · 13.1, 13.3

admissible words · 33.1, 33.3

adversarial records · 7.2

agreement on a mask · 2.1

alignment with a comparator · 10.1, 10.2

associative recall · 27.3

attention weights · 25.1, 25.2

bag equality · 17.1, 17.3

bag size · 17.2

bilinear pairing · 9.1

binary words · 1.1

binomial coefficients · 32.1

bounded search · 30.1

budget monotonicity · 30.4

cache eviction · 26.2

candidate elimination · 31.1, 31.3

cardinality by sections · 1.1

case enumeration · 8.1, 8.4

cauchy Schwarz inequality · 9.2, 9.3

changing representatives · 17.1, 17.2

closed walks · 22.3

coefficient updates · 15.3

color refinement · 19.1, 19.2

committee size · 38.3, 38.4

commutative aggregation · 17.1, 20.2

comparator loss · 11.1, 11.2, 11.3

comparison of strategies · 8.3

complete mistake trees · 7.1, 7.2, 7.3

compression by coordinates · 4.1, 4.2

conditional gradients · 38.2, 38.3

conditional validation bound · 34.1

confidence tolerance · 33.4

conflicting assignments · 27.4

conserved pairing · 16.1

consistent candidates · 33.2, 33.3

constant initial features · 21.1

constant reproduction · 25.3

contradictory labels · 5.3

contrast between vertices · 24.2

cost of a coupling · 35.1, 35.2

count histogram · 17.3

counterexample-guided synthesis · 31.1, 31.2

countermodel · 29.4, 30.4

counting measure · 33.1

coupling through a middle population · 36.1

curvature cost · 38.2

cycle of length six · 21.2, 22.3

decoder of a color · 19.2

degree as a distinguishing test · 19.3

degree bound · 23.2

depth test · 8.1, 8.4

depth under restriction · 7.1

design matrix · 12.1, 12.2

deterministic predictors · 6.1, 7.2

diagonal sum · 22.2, 22.3

dictionary test · 37.3

dimension cutoff · 3.3, 3.4

double extensions · 1.2, 2.3, 3.1, 4.1

dual potentials · 35.2

dual residual · 15.2

empty mask · 2.3

encoding a bag · 17.2

endpoint lists · 22.1

entailment · 29.2, 29.3

equality reflection · 22.2

error budget for deletion · 26.2

error count · 6.1, 6.2

error cutoff · 33.2, 34.3

error propagation in a network · 23.1, 23.2

exact matching · 27.3

expressivity of a vertex update · 19.2

extremal families · 4.3

failure scan · 31.2

feature types · 18.1, 19.1

filtering rules · 5.1, 5.2

filtering selections · 32.2

fitted values · 12.3, 14.2, 16.2

fixed-pool success fraction · 32.3

flow constraints · 35.1

fuel for synthesis · 31.3

full family · 1.3, 3.4

full traces and trees · 7.3

gluing plans · 36.1

goal match · 29.1, 29.4

gradient descent · 13.1, 13.2, 15.3

gradient in a prompt · 28.1, 28.2

gram matrix · 15.1, 15.2, 15.3

halving bound · 6.2, 6.3

hamming ball · 3.2, 4.3

height of a tree · 30.1

hinge loss · 11.1, 11.3

holdout selection · 34.1, 34.2

in-context learning · 28.2, 28.3

inbox · 18.1, 18.2

inclusion and exclusion · 1.1

inclusion under compression · 4.1

initialization dependence · 16.2, 16.3

inspection list · 20.1, 21.1

interpolation · 16.3

interpretation of atoms · 29.2

kernel of a Gram map · 15.3

last iterate bound · 13.2

least squares · 12.1, 12.2, 12.3

line search · 9.3

linear attention · 28.2

linear minimization · 38.1

local transport · 18.2, 22.2

loss monotonicity · 13.1, 13.2

loss under shift · 36.3

majority vote · 6.2, 6.3, 7.3

margin deficit · 10.2

marginal distributions · 35.1, 36.1

mask weight · 3.2, 3.3

mean preservation · 24.1

memorization · 34.3, 34.4

mergeable summaries · 26.1

message passing · 18.1, 21.1, 23.2

minimum norm solution · 16.2

mistake budget · 8.2, 8.3

mixture weights · 37.1

multiplicity · 17.3, 20.2

nearest minimizer · 16.2

negative weights · 25.5

nested sections · 4.1, 4.2

normal equations · 12.2, 12.3, 13.3, 16.2

normalization · 25.1, 26.1

null directions · 12.3, 16.1, 16.3

observation coordinates · 15.2

opposite examples · 10.2

optimal transport · 35.2

pair states · 22.1

parameter contraction · 13.3

parameter stability · 14.2, 14.3

pascal recurrence · 3.2, 3.4

penalty comparison · 14.3

perceptron mistake bound · 10.1

permutation of tokens · 27.2

polarization identity · 9.3

pool size lower bound · 7.1

pooling · 20.1, 20.2

positional information · 27.2, 27.4

positive semidefiniteness · 15.1

predeclared cover · 34.4

prediction discrepancy · 13.3

prediction diversity · 37.2

prediction stability · 14.3

premise retrieval · 30.3, 30.4

primal and dual equality · 35.2

projection of a family · 1.2, 2.1, 3.1, 4.1

proof tree · 29.1, 30.1

proposal counts · 34.2

quadratic penalty · 14.1

query list · 5.1, 5.3, 7.3

quotient by permutation · 17.1

ranked prefix · 32.4

readout · 20.1

realizability of labels · 2.1, 5.2

receptive field · 18.3

record concatenation · 5.2, 6.1

rectification · 23.1

refreshing residuals · 28.3, 28.4

regression ensemble · 37.1

regret bound · 11.2, 11.3

regular graphs · 21.1

relabeling · 18.2, 20.1

repeated edges · 23.1, 23.2

repeated observations · 5.3

residual mixing · 24.1, 24.2

residual orthogonality · 9.3, 12.3

response perturbations · 14.2

ridge certificate · 14.1, 14.2, 15.2

sampling with replacement · 33.1, 34.3, 32.4

sampling without replacement · 32.1, 32.4

sauer Shelah bound · 3.3, 4.3

sections of a family · 1.1, 2.1, 4.2, 5.1

semantic completeness · 29.3

separator rescaling · 10.2

shadow monotonicity · 2.2, 3.1

shadow of a family · 2.2, 3.1, 4.2

shadow size bound · 3.1

shadows after compression · 4.2

shattering · 2.1, 2.2, 2.3, 4.2

signed vote gap · 27.1

smoothing · 24.2

soundness of acceptance · 29.2

sparse ensemble · 38.4

specification by tests · 31.4

spread of predictions · 37.2

squared distance update · 9.3, 11.1

stale values · 28.4

step size tuning · 11.3

streaming attention · 26.1

strict improvement · 12.2

subdatabase · 30.3

sum as readout · 20.2

terminal votes · 6.2, 6.3

tie conventions · 6.2, 10.2

tightness of the deletion bound · 26.3

trace of a rule list · 5.1, 5.3, 7.3

transport of predictions · 36.3, 36.4

triangle bound · 36.2

triangles · 21.2, 22.3

union bound · 33.2, 33.4

unique positive rule · 8.4

value perturbations · 25.2

version space · 5.2, 6.1, 6.2

warm start · 11.2, 11.3

wrong branch · 8.2

zero measured size · 9.1, 15.2

-/
