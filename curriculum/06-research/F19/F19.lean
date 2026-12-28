import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Stability and Neostability

Which questions can a single formula ask? Imagine that a hospital stores
one row for each patient and that a parameter specifies a test. A column
marks all the patients who pass that test. Changing a threshold can move
a boundary through an ordered list. Changing a freely chosen set of names
can select exactly the people we want. Both operations can produce many
different columns. Only one can produce every column on any finite sample.

This distinction is the beginning of the subject. We work first with a
single relation. This keeps the combinatorial part of the argument visible
even to a reader who has never built a saturated model. By the end we will
know why the independence property forces the order property, why the
converse fails, and what survives when the table is transposed.

A reader needs functions, elementary logic and finite sets. The notation
R(x,y) means that the entry at row x and column y is true. A predicate on
a set is a yes-or-no question about its elements. A subset and its membership
predicate will often play the same role.
-/

namespace F19

variable {X Y : Type} {R : X → Y → Prop} {n : Nat}

/-!
## 1. Reading a staircase

Take three rows with labels 0, 1 and 2. Ask in turn whether the row label
is at most 0, at most 1 and at most 2. Reading down the columns gives
100, 110 and 111. A one records a true entry. If someone hides the labels
but leaves those nine answers, we can reconstruct the order of the rows
by the first column in which a one appears.

### The finite experiment

Write I(n) for the indices 0 through n minus one. An n-ladder for R is
a choice of rows a(i) and columns b(j), with i and j in I(n), for which
R(a(i),b(j)) holds exactly when i ≤ j. This is also called a half-graph.
We include the diagonal. A ladder of size zero requires no witnesses at
all. A ladder of size one requires one true entry.

The order property means that there is an n-ladder for every natural n.
We call R stable when it omits a ladder of some finite size. In Lean,
Fin n is I(n) and i.val is the underlying natural number.

A partitioned first-order formula with object variables x and parameter
variables y defines such a table in each structure. Stability of a formula
relative to a theory asks for a uniform bound across its models. We keep
the structure fixed for now. This distinction matters for a collection of
finite tables whose sizes grow without bound.
-/

def Ladder (R : X → Y → Prop) (n : Nat) : Prop :=
  ∃ (a : Fin n → X) (b : Fin n → Y),
    ∀ i j, R (a i) (b j) ↔ i.val ≤ j.val

def Stable (R : X → Y → Prop) : Prop :=
  ∃ n, ¬ Ladder R n

/-!
### Lemma 1.1. Distinct witnesses

Every ladder uses distinct rows and distinct columns. Suppose that two
indices i and j name the same row. The true diagonal entry in column i
then shows j ≤ i. The true diagonal entry in column j gives i ≤ j.
Antisymmetry gives equality. For columns, compare their entries in rows
i and j instead. This proof also explains why no distinctness clause was
needed in the definition.
-/

theorem ladder_separates (a : Fin n → X) (b : Fin n → Y)
    (h : ∀ i j, R (a i) (b j) ↔ i.val ≤ j.val) :
    Function.Injective a ∧ Function.Injective b := by
  constructor
  · intro i j e
    have ij := (h i j).mp (e.symm ▸ (h j j).mpr (Nat.le_refl _))
    have ji := (h j i).mp (e ▸ (h i i).mpr (Nat.le_refl _))
    exact Fin.ext (Nat.le_antisymm ij ji)
  · intro i j e
    have ij := (h i j).mp (e ▸ (h i i).mpr (Nat.le_refl _))
    have ji := (h j i).mp (e.symm ▸ (h j j).mpr (Nat.le_refl _))
    exact Fin.ext (Nat.le_antisymm ij ji)

/-!
### Exercise 1.2. Equality

Can equality on an infinite set have the order property? Find the first
obstruction. Then determine when equality has a ladder of size one.

Hint. Look at the last column in a two-row staircase.

Solution. In a ladder of size two the last column contains two ones.
For equality both rows must equal the same column label. This contradicts
Lemma 1.1. One row works exactly when there is an element to use twice.
Thus the obstruction at two is sharp on every nonempty domain. The
argument does not use infinity.
-/

theorem equality_stable (X : Type) : Stable (@Eq X) := by
  refine ⟨2, ?_⟩
  rintro ⟨a, b, h⟩
  have e0 := (h 0 1).mpr (by decide)
  have e1 := (h 1 1).mpr (by decide)
  have bad := (ladder_separates a b h).1 (e0.trans e1.symm)
  exact (by decide : (0 : Fin 2) ≠ 1) bad

theorem one_equality (X : Type) :
    Ladder (@Eq X) 1 ↔ Nonempty X := by
  constructor
  · rintro ⟨a, _, _⟩
    exact ⟨a 0⟩
  · rintro ⟨x⟩
    refine ⟨fun _ => x, fun _ => x, ?_⟩
    intro i j
    exact iff_of_true rfl (by omega)

/-!
## 2. Every possible answer

Keep the rows fixed while changing the column. The trace of a column on
the sample is the set of row indices where it reads one. We say that the
sample is shattered if every subset is a trace, including the empty set.
A sample of two rows thus needs columns reading 00, 01, 10 and 11.
A two-ladder asks only for 10 and 11.

The order of quantifiers does real work here. First choose the sample.
For every predicate on its indices one may then choose a new column.
Allowing the sample to change along with the predicate would erase the
test. Requiring one column to realize all answers would make it impossible
even on one row.

Write Shatters R n for the existence of a shattered sample of length n.
The independence property, abbreviated IP, is shattering at every finite
size. NIP is the existence of a size that cannot be shattered. On an empty
sample there is still one predicate up to equivalence. Its realization
requires the parameter set to have an element.
-/

def Shatters (R : X → Y → Prop) (n : Nat) : Prop :=
  ∃ a : Fin n → X, ∀ s : Fin n → Prop, ∃ y, ∀ i, R (a i) y ↔ s i

def NIP (R : X → Y → Prop) : Prop :=
  ∃ n, ¬ Shatters R n

/-!
### Theorem 2.1. Stability implies NIP

If R shatters n rows, it has an n-ladder on those very rows. In particular
the same forbidden size witnesses both stability and NIP whenever stability
is available.

Proof. Let a be a shattered sample. For column j ask for the predicate
that accepts the indices up to and including j. Choose a realizing column
for each of these requests. The resulting matrix is the required
staircase. If a particular size of staircase is impossible, shattering
at that size is impossible as well.

The proof chooses a column for each member of a finite index type. The
Lean term uses a general choice operator to assemble the function b.
The combinatorial extraction uses only the n requests just displayed.
-/

theorem ladder_of_shattering (h : Shatters R n) : Ladder R n := by
  obtain ⟨a, all⟩ := h
  have req (j : Fin n) := all (fun i => i.val ≤ j.val)
  exact ⟨a, fun j => Classical.choose (req j),
    fun i j => Classical.choose_spec (req j) i⟩

theorem stable_nip (h : Stable R) : NIP R := by
  obtain ⟨m, missing⟩ := h
  exact ⟨m, fun rich => missing (ladder_of_shattering rich)⟩

/-!
### Example 2.2. The full membership table

Use natural numbers as rows and arbitrary predicates on natural numbers
as columns. The entry at x and p is p(x). Every finite size is shattered.
Take the first n numbers. A predicate s on their labels extends to all
numbers by declaring x to pass when some chosen label i has value x and
s(i) holds. For a sampled number the witnessing index must be its own
label because equal values give equal finite indices. This proves both
directions of the trace condition. It follows that this table is neither
NIP nor stable.
-/

def Member (x : Nat) (p : Nat → Prop) := p x

theorem member_shatters (n : Nat) : Shatters Member n := by
  refine ⟨Fin.val, ?_⟩
  intro s
  refine ⟨fun x => ∃ i, i.val = x ∧ s i, ?_⟩
  intro i
  constructor
  · rintro ⟨j, e, hj⟩
    exact (Fin.ext e : j = i) ▸ hj
  · exact fun hi => ⟨i, rfl, hi⟩

theorem member_not_nip : ¬ NIP Member := by
  rintro ⟨m, h⟩
  exact h (member_shatters m)

theorem member_unstable : ¬ Stable Member :=
  fun h => member_not_nip (stable_nip h)

/-!
## 3. A threshold remembers order

A shop gives a discount when a price x does not exceed the budget y.
As y increases, no item loses the discount. This monotonicity forces
a severe restriction on the traces. Still, recording exactly when each
price first qualifies produces arbitrarily long ladders.

### Proposition 3.1. Nested rows cannot shatter a pair

Call two rows comparable if every column accepted by one is accepted by
the other, in at least one direction. Suppose every pair of rows is
comparable. On a shattered pair we could request a column selecting only
the first row and one selecting only the second. The first request
rules out inclusion in one direction and the second rules out the reverse.
This contradicts comparability. Notice that we make no assumption about
a global ordering of the columns.
-/

def Nested (R : X → Y → Prop) : Prop :=
  ∀ x z, (∀ y, R x y → R z y) ∨ (∀ y, R z y → R x y)

theorem nested_omits_pair (h : Nested R) : ¬ Shatters R 2 := by
  rintro ⟨a, realize⟩
  obtain ⟨u, hu⟩ := realize (fun i => i = 0)
  obtain ⟨v, hv⟩ := realize (fun i => i = 1)
  rcases h (a 0) (a 1) with left | right
  · have bad := (hu 1).mp (left u ((hu 0).mpr rfl))
    exact (by decide : (1 : Fin 2) ≠ 0) bad
  · have bad := (hv 0).mp (right v ((hv 1).mpr rfl))
    exact (by decide : (0 : Fin 2) ≠ 1) bad

/-!
### Theorem 3.2. An unstable NIP relation

The relation x ≤ y on natural numbers is NIP and unstable. Given two
prices, the cheaper one qualifies whenever the dearer one does. By totality
one of the two inclusions in Proposition 3.1 always holds. On the other
hand, choose a(i) = i and b(j) = j at every finite size. The truth
condition is precisely the ladder condition, so there is no forbidden size.

Try the prices 7, 2 and 5 in that order. The possible columns are 000,
010, 011 and 111. Sorting the rows makes the staircase visible. A quick
count of the ones alone would have lost the distinction between 010 and
100. Shattering is about the positions of those ones.
-/

def Threshold (x y : Nat) : Prop := x ≤ y

theorem threshold_nip : NIP Threshold := by
  refine ⟨2, nested_omits_pair ?_⟩
  intro x z
  rcases Nat.le_total x z with xz | zx
  · exact Or.inr (fun _ h => Nat.le_trans xz h)
  · exact Or.inl (fun _ h => Nat.le_trans zx h)

theorem threshold_unstable : ¬ Stable Threshold := by
  rintro ⟨k, missing⟩
  exact missing ⟨Fin.val, Fin.val, fun _ _ => Iff.rfl⟩

/-!
### Exercise 3.3. The exact dimension

The VC dimension is the greatest size of a shattered sample when such a
greatest size exists. Find it for natural-number thresholds. Explain why
a shattered triple could not evade a bound stated only for pairs.

Hint. Try a positive price. Then extend requests on a smaller sample by
rejecting all additional indices.

Solution. Take price 1. Budget 0 rejects it and budget 1 accepts it.
All indices in a singleton sample are the same. More generally, if m ≤ n,
include the first m indices among the n. An arbitrary request s on those
m indices extends by accepting index j just when some accepted i maps to j.
The inclusion is injective, so restricting back recovers exactly s.
Thus shattering any size at least two would imply shattering two.
The dimension is one. Price zero would have been a poor choice for the
first experiment because every natural budget accepts it.
-/

theorem threshold_one : Shatters Threshold 1 := by
  refine ⟨fun _ => 1, ?_⟩
  intro s
  by_cases h : s 0
  · exact ⟨1, fun i => iff_of_true (Nat.le_refl 1)
      ((show (0 : Fin 1) = i by omega) ▸ h)⟩
  · refine ⟨0, fun i => iff_of_false (show ¬ (1 : Nat) ≤ 0 by decide) ?_⟩
    exact fun hi => h ((show i = (0 : Fin 1) by omega) ▸ hi)

theorem restrict_sample {m : Nat} (le : m ≤ n) (h : Shatters R n) :
    Shatters R m := by
  obtain ⟨a, all⟩ := h
  let f : Fin m → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩
  refine ⟨fun i => a (f i), ?_⟩
  intro s
  obtain ⟨b, hb⟩ := all (fun j => ∃ i, f i = j ∧ s i)
  refine ⟨b, fun i => (hb (f i)).trans ?_⟩
  constructor
  · rintro ⟨j, e, hj⟩
    have e' : j = i := Fin.ext (congrArg (fun z : Fin n => z.val) e)
    exact e' ▸ hj
  · exact fun hi => ⟨i, rfl, hi⟩

theorem threshold_bound {m : Nat} (hm : 2 ≤ m) :
    ¬ Shatters Threshold m := by
  have nest : Nested Threshold := by
    intro x z
    rcases Nat.le_total x z with xz | zx
    · exact Or.inr (fun _ h => Nat.le_trans xz h)
    · exact Or.inl (fun _ h => Nat.le_trans zx h)
  exact fun h => nested_omits_pair nest (restrict_sample hm h)

/-!
## 4. Turning the table on its side

Suppose that the rows are people and the columns are committees. We can
ask whether a small group of people experiences every possible membership
pattern as committees vary. We can also ask whether a small group of
committees has every possible membership pattern among the people. In
general those two experiments have different sizes.

Write T for the transpose, with T(y,x) defined to mean R(x,y). A ladder
of size n survives transposition without any loss. Exchange the two lists
and read both backwards. The old entry has row n minus 1 minus j and
column n minus 1 minus i. Its truth condition is exactly i ≤ j. This works
also for n equal to zero, since no index ever has to be evaluated. Applying
the argument twice gives the equivalence of the two stability statements.
-/

def dual (R : X → Y → Prop) (y : Y) (x : X) := R x y

theorem transpose_ladder (h : Ladder R n) : Ladder (dual R) n := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨fun i => b i.rev, fun j => a j.rev,
    fun i j => (h j.rev i.rev).trans Fin.rev_le_rev⟩

theorem transpose_stable : Stable (dual R) ↔ Stable R := by
  constructor
  · rintro ⟨k, miss⟩
    exact ⟨k, fun h => miss (transpose_ladder h)⟩
  · rintro ⟨k, miss⟩
    exact ⟨k, fun h => miss (transpose_ladder h)⟩

/-!
### A binary address for each request

For shattering, reversing the lists is too weak. We need to place a
different row at each possible binary address. First we verify that a
predicate on m indices can be encoded injectively by a number below
2 to the power m. Give the empty predicate address zero. At the next
step, double the address of the tail and add one if the first entry is
true. The resulting number is strictly below twice the old bound. If two
addresses agree, parity gives the first truth value. Removing that bit
gives equal tail addresses, hence equal tails by induction. Agreement at
each position gives equality of predicates.

For three bits, the request true, false, true gets address five. The first
bit is the least significant. The use of classical logic in the next
definition lets us encode arbitrary propositions, even in the absence of
a supplied decision algorithm.
-/

open Classical in
noncomputable def address : (m : Nat) → (Fin m → Prop) → Fin (2 ^ m)
  | 0, _ => ⟨0, by decide⟩
  | m+1, s =>
    let t := address m (fun i => s i.succ)
    ⟨2 * t.val + (if s 0 then 1 else 0), by
      rw [Nat.pow_succ]
      split <;> omega⟩

theorem address_injective (m : Nat) : Function.Injective (address m) := by
  induction m with
  | zero =>
    intro s t _
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    intro s t eq
    have h := congrArg Fin.val eq
    simp only [address] at h
    have pair : (s 0 ↔ t 0) ∧
        address m (fun i => s i.succ) = address m (fun i => t i.succ) := by
      split at h <;> split at h
      · exact ⟨iff_of_true ‹s 0› ‹t 0›, Fin.ext (by omega)⟩
      · omega
      · omega
      · exact ⟨iff_of_false ‹¬ s 0› ‹¬ t 0›, Fin.ext (by omega)⟩
    have tails := ih pair.2
    funext i
    exact Fin.cases (motive := fun j => s j = t j)
      (propext pair.1) (fun j => congrFun tails j) i

/-!
### Theorem 4.1. Dual shattering

If R shatters 2 to the power m rows, its transpose shatters m rows.

Proof. Give each predicate s on m indices the row with address s. For each
index j ask for a column whose accepted addresses are exactly the codes
of predicates that are true at j. This is a legitimate request on the
large sample. The resulting m columns are our new rows. To realize any
pattern s across them, take the old row at its address. The column for j
accepts that row if s is true at j. Conversely, if it accepts, some
predicate true at j must have the same address as s. Injectivity identifies
that predicate with s. These are the two halves of shattering.

For m equal to two, label four rows 00, 10, 01 and 11. Choose two columns
selecting the second and fourth rows, then the third and fourth rows.
Reading the row pairs across these columns recovers all four requests.
The large sample allowed many other columns. Only these two are needed.
-/

theorem dual_shattering (m : Nat) (h : Shatters R (2 ^ m)) :
    Shatters (dual R) m := by
  obtain ⟨a, realize⟩ := h
  have req (j : Fin m) := realize
    (fun i => ∃ s : Fin m → Prop, address m s = i ∧ s j)
  refine ⟨fun j => Classical.choose (req j), ?_⟩
  intro s
  refine ⟨a (address m s), fun j => ?_⟩
  apply (Classical.choose_spec (req j) (address m s)).trans
  constructor
  · rintro ⟨t, eq, ht⟩
    exact address_injective m eq ▸ ht
  · exact fun hs => ⟨s, rfl, hs⟩

/-!
### Corollary 4.2. NIP is symmetric

Suppose R fails to shatter m rows. If its transpose shattered 2 to the
power m rows, the theorem applied to the transpose would force R to
shatter m rows. This is a contradiction. The argument in the other
direction is the same implication with the roles reversed. As a
quantitative consequence, a bound on the dimension on one side gives an
explicit, possibly much larger, bound on the other.
-/

theorem dual_nip (h : NIP R) : NIP (dual R) := by
  obtain ⟨m, miss⟩ := h
  exact ⟨2 ^ m, fun rich => miss (dual_shattering m rich)⟩

theorem transpose_nip : NIP (dual R) ↔ NIP R :=
  ⟨fun h => dual_nip h, dual_nip⟩

/-!
### Workshop 4.3. Relabelling and restriction

A relation S is obtained by sampling R if maps f and g send a row and a
column of S to a row and a column of R and preserve the truth value at
every pair. Neither map has to be injective. Can sampling turn an NIP
relation into one with IP? Can it turn a stable relation into an unstable
one?

Hint. Work backwards from a forbidden finite configuration.

Solution. Send each row and column of an S-ladder to its image. The
entrywise equivalence gives an R-ladder of the same size. For a shattered
sample, first send its rows across. For each request use the image of the
column that realizes the request in S. This realizes it in R. Both
answers are therefore negative. The proof is deliberately about sampling.
Adding entirely new relations or projecting an arbitrary extra quantified
variable would require a different argument.

In the following lines, sample is the restricted relation written in
expanded form. Its definitional equality with the restricted table makes
the entrywise step invisible in the proof term.
-/

variable {U V : Type}

def sample (R : X → Y → Prop) (f : U → X) (g : V → Y) (u : U) (v : V) :=
  R (f u) (g v)

theorem sample_stable (h : Stable R) (f : U → X) (g : V → Y) :
    Stable (sample R f g) := by
  obtain ⟨k, miss⟩ := h
  refine ⟨k, ?_⟩
  rintro ⟨a, b, hab⟩
  exact miss ⟨fun i => f (a i), fun j => g (b j), hab⟩

theorem sample_nip (h : NIP R) (f : U → X) (g : V → Y) :
    NIP (sample R f g) := by
  obtain ⟨k, miss⟩ := h
  refine ⟨k, ?_⟩
  rintro ⟨a, all⟩
  refine miss ⟨fun i => f (a i), ?_⟩
  intro s
  obtain ⟨b, hb⟩ := all s
  exact ⟨g b, hb⟩

/-!
### Reading further

The three examples distinguish three behaviors of individual relations.
Equality forbids even a two-ladder. Natural-number thresholds carry order
but omit a shattered pair. The full membership relation realizes every
finite trace. To move from a table to a theory one must specify exactly
which formulas and which models are being quantified over. The next
question is how witnesses in different models can be assembled by
compactness.

For the model-theoretic setting, see Pierre Simon, A Guide to NIP
Theories, Lecture Notes in Logic 44, Cambridge University Press, 2015,
Chapter 2. The finite arguments above require no compactness theorem or
choice of a monster model.
-/

end F19
