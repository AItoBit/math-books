/-!
# Three arguments to keep at hand

## Where compactness enters a proof

Suppose the observations on a class of structures force a conclusion. How much of that evidence does a proof actually need? In the elementary example of transitivity, two edges and the transitivity law already force the third edge. An infinite theory offers no such obvious stopping point.

Call a family of requirements finitely satisfiable if every finite list of requirements has a common model. Here a requirement is represented by its truth predicate on a type of models. This suppresses syntax, so the compactness assumption below is essential. For arbitrary predicates compactness can fail. On the natural numbers require the chosen number to exceed each given bound. Every finite list has a solution. The whole family has none.

The following finite consequence lemma assumes compactness for failures of the proposed conclusion. In a first-order setting the failure is expressed by the negation of a sentence. Apply compactness to the theory together with that negation. The full first-order compactness theorem appears in the accompanying Satisfiability development.

**Proof.** Suppose that no finite list suffices. For any proposed list there must be a model satisfying the list and falsifying the conclusion, since otherwise that list would suffice. Compactness yields a single countermodel meeting all requirements. This contradicts the stated consequence.
-/

namespace ModelTheoryWorkshop

theorem finiteEvidence {M I : Type} (req : I → M → Prop) (goal : M → Prop)
    (compact :
      (∀ s : List I, ∃ m, (∀ i ∈ s, req i m) ∧ ¬ goal m) →
      ∃ m, (∀ i, req i m) ∧ ¬ goal m)
    (forced : ∀ m, (∀ i, req i m) → goal m) :
    ∃ s : List I, ∀ m, (∀ i ∈ s, req i m) → goal m := by
  apply Classical.byContradiction
  intro fail
  have localFailure : ∀ s : List I, ∃ m, (∀ i ∈ s, req i m) ∧ ¬ goal m := by
    intro s
    apply Classical.byContradiction
    intro none
    apply fail
    refine ⟨s, ?_⟩
    intro m hm
    exact Classical.byContradiction (fun bad => none ⟨m, hm, bad⟩)
  obtain ⟨m, hm, bad⟩ := compact localFailure
  exact bad (forced m hm)

/-!
## Eliminating a point between bounds

Consider a dense strict linear order without endpoints. Density means that whenever a is below b, some point lies strictly between them. A strict order is transitive and irreflexive. Linearity makes distinct elements comparable. The endpoint condition means there is a point on either side of each element.

For example, a point above both 2 and 5 but below 6 exists in the rational order. The midpoint of 5 and 6 works. The integers show why the density assumption is important. They satisfy both required comparisons with 6 yet leave no room for the new point.

**Elimination step.** A witness above a and b and below c exists exactly when both a and b are below c. Transitivity gives necessity. Conversely compare a and b. Choose a point between the larger lower bound and c, then use transitivity for the smaller bound. If the bounds coincide, use density once. This proof only uses the displayed properties.
-/

theorem eliminateInterval {A : Type} (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (a b c : A) :
    (∃ z, r a z ∧ r b z ∧ r z c) ↔ r a c ∧ r b c := by
  constructor
  · rintro ⟨z, ha, hb, hc⟩
    exact ⟨step a z c ha hc, step b z c hb hc⟩
  · rintro ⟨ha, hb⟩
    rcases linear a b with h | e | h
    · obtain ⟨z, hz, hc⟩ := dense b c hb
      exact ⟨z, step a b z h hz, hz, hc⟩
    · subst b
      obtain ⟨z, hz, hc⟩ := dense a c ha
      exact ⟨z, hz, hz, hc⟩
    · obtain ⟨z, hz, hc⟩ := dense a c ha
      exact ⟨z, hz, step b a z h hz, hc⟩

/-!
**Exercise.** Eliminate one existential quantifier in an arbitrary formula of the pure strict order language, assuming the inner formula has no quantifiers.

**Hint.** Put the Boolean combination in disjunctive normal form and distribute the quantifier across its finite disjunction.

**Solution.** Expand a failed strict comparison into equality or the reverse comparison. Similarly replace a disequality by the two possible strict comparisons. Remove reflexive comparisons according to their truth value. Each remaining conjunction either specifies the new point by an equality, in which case substitute that value throughout, or gives finitely many strict upper and lower bounds. Conditions that omit the new variable can be kept unchanged.

When both lists are nonempty require every lower bound to be below every upper bound. These finitely many comparisons suffice by taking a greatest lower entry and a least upper entry and using density. A single nonempty list is handled by the absence of endpoints. With both lists empty use nonemptiness. The resulting disjunction is quantifier-free. Negation converts universal quantification to the existential case. Induction from the innermost binder eliminates all quantifiers. The rest of this workshop formalizes witness elimination for lists of bounds and for finite disjunctions of normalized clauses. The conversion of arbitrary Boolean syntax to that normal form remains a separate step.

## From two inequalities to arbitrarily many

The choice of witness should be uniform in the length of the lists. In the rational order, require a point above 1, 3 and 2 and below 9 and 5. The tightest lower bound is 3 and the tightest upper bound is 5, so 4 works. Repetitions change neither conclusion. A list is useful here because a formula can repeat a parameter and because we can prove statements about lists by induction.

Write r for the strict comparison and use the relation x ≤ y defined by x = y or r x y. Transitivity of r gives transitivity of this auxiliary relation. Totality says that for any two elements at least one dominates the other. In a nonempty list a maximum can be chosen from the entries themselves. To see this, start with the head as the maximum of a singleton. If the tail is nonempty, compare the head with a maximum of the tail. When the head dominates that maximum, transitivity makes the head dominate every tail entry. Otherwise the tail maximum dominates the entire list. The same argument in the reversed relation finds a minimum.

**Theorem.** Given two nonempty lists of strict lower and upper bounds, a common witness exists exactly when every lower entry precedes every upper entry.

**Proof.** Transitivity through a witness gives each requested comparison. In the reverse direction take a maximum lower entry and a minimum upper entry. Both are drawn from their own lists, so the comparisons give a strict inequality between them. Density supplies a point between these two selected entries. Every lower entry either equals the maximum or lies strictly before it. In the latter case use transitivity to reach the witness. Every upper entry either equals the minimum or lies strictly after it, so the same reasoning applies on that side.

**Exercise.** Explain why replacing strict pairwise comparisons by weak ones is insufficient, even when neither list is empty and the order is dense.

**Solution.** Use the singleton list containing 0 on both sides. Their weak comparison holds by equality. A strict witness would satisfy 0 < z < 0 and transitivity would give 0 < 0, contradicting irreflexivity.

The Lean proof isolates the list argument from order theory. The helper only needs a transitive, total relation and returns an entry together with the evidence that it dominates the list. In the theorem we use it once for the weak comparison and once for its reverse.
-/

theorem listDominatingEntry {A : Type} (le : A → A → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (total : ∀ x y, le x y ∨ le y x) (head : A) (tail : List A) :
    ∃ m, m ∈ head :: tail ∧ ∀ a ∈ head :: tail, le a m := by
  induction tail generalizing head with
  | nil =>
    have reflexive : le head head := (total head head).elim id id
    refine ⟨head, List.mem_cons_self, ?_⟩
    intro a ha
    have same : a = head := List.mem_singleton.mp ha
    simpa [same] using reflexive
  | cons next rest ih =>
    obtain ⟨m, hm, dominates⟩ := ih next
    rcases total head m with h | h
    · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | mem
      · simpa [eq] using h
      · exact dominates a mem
    · refine ⟨head, List.mem_cons_self, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | mem
      · subst a
        exact (total head head).elim id id
      · exact trans a m head (dominates a mem) h

theorem eliminateFiniteInterval {A : Type} (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (lo hi : A) (lower upper : List A) :
    (∃ z, (∀ a ∈ lo :: lower, r a z) ∧
      (∀ b ∈ hi :: upper, r z b)) ↔
    (∀ a ∈ lo :: lower, ∀ b ∈ hi :: upper, r a b) := by
  let weak := fun x y => (x : A) = y ∨ r x y
  have weakTrans : ∀ x y z, weak x y → weak y z → weak x z := by
    intro x y z hxy hyz
    rcases hxy with eq | hxy
    · cases eq
      exact hyz
    rcases hyz with eq | hyz
    · cases eq
      exact Or.inr hxy
    · exact Or.inr (step x y z hxy hyz)
  have weakTotal : ∀ x y, weak x y ∨ weak y x := by
    intro x y
    rcases linear x y with xy | eq | yx
    · exact Or.inl (Or.inr xy)
    · exact Or.inl (Or.inl eq)
    · exact Or.inr (Or.inr yx)
  constructor
  · rintro ⟨z, left, right⟩ a ha b hb
    exact step a z b (left a ha) (right b hb)
  · intro comparisons
    obtain ⟨a, ha, greatest⟩ := listDominatingEntry weak weakTrans weakTotal lo lower
    obtain ⟨b, hb, least⟩ := listDominatingEntry (fun x y => weak y x)
      (fun x y z hxy hyz => weakTrans z y x hyz hxy)
      (fun x y => (weakTotal x y).symm) hi upper
    obtain ⟨z, left, right⟩ := dense a b (comparisons a ha b hb)
    refine ⟨z, ?_, ?_⟩
    · intro x hx
      rcases greatest x hx with eq | lt
      · simpa [eq] using left
      · exact step x a z lt left
    · intro y hy
      rcases least y hy with eq | lt
      · simpa [eq] using right
      · exact step z b y right lt

/-!
## What if there is no bound on one side?

Take the rational constraints 7 < z and 11 < z, with no upper bound.
There is no pair of bounds to compare, and a witness such as 12 exists.
In the nonpositive rational numbers the constraint 0 < z would fail.
An upper endpoint can therefore obstruct a witness even in a dense order.
The missing condition here is that every point has a strictly greater point.
For an upper list with no lower bounds, we need the corresponding condition
in the opposite direction.

**Lemma.** Let r be transitive, with any two elements strictly comparable
unless they are equal. Assume a nonempty domain and assume each point has
a strictly greater point. Then every finite list has a point strictly above
all its entries.

**Proof.** For the empty list choose any point. For a head a and a tail,
induction supplies a witness w for the tail. If a precedes w, then w
serves again. If a equals w, take a point above w. If w precedes a,
take a point above a. Transitivity shows that every tail entry precedes
the new point in the last two cases.
-/

theorem existsBeyondBounds {A : Type} [Nonempty A] (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (unbounded : ∀ x, ∃ y, r x y) (bounds : List A) :
    ∃ z, ∀ x ∈ bounds, r x z := by
  induction bounds with
  | nil =>
    obtain ⟨z⟩ := ‹Nonempty A›
    exact ⟨z, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a tail ih =>
    obtain ⟨w, hw⟩ := ih
    rcases linear a w with aw | eq | wa
    · refine ⟨w, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact aw
      · exact hw x hx
    · subst a
      obtain ⟨z, wz⟩ := unbounded w
      refine ⟨z, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact wz
      · exact step x w z (hw x hx) wz
    · obtain ⟨z, az⟩ := unbounded a
      refine ⟨z, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact az
      · exact step x w z (hw x hx) (step w a z wa az)

/-!
**Theorem.** In a nonempty dense strict linear order without endpoints,
a point strictly between two finite lists of bounds exists if and only if
every lower entry precedes every upper entry. The lists may be empty.

**Proof.** Every witness yields the comparisons by transitivity. If both
lists are nonempty, the finite interval theorem selects a witness between
the greatest lower entry and the least upper entry. If the upper list is
empty, the preceding lemma yields a point above the lower list. If the
lower list is empty, apply that lemma in the reversed order to obtain a
point below the upper list. With two empty lists either application gives
a point because the domain is nonempty.
-/

theorem eliminateBounds {A : Type} [Nonempty A] (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (above : ∀ x, ∃ y, r x y) (below : ∀ x, ∃ y, r y x)
    (lower upper : List A) :
    (∃ z, (∀ a ∈ lower, r a z) ∧ (∀ b ∈ upper, r z b)) ↔
    (∀ a ∈ lower, ∀ b ∈ upper, r a b) := by
  constructor
  · rintro ⟨z, left, right⟩ a ha b hb
    exact step a z b (left a ha) (right b hb)
  · intro comparisons
    cases lower with
    | nil =>
      have reverseLinear : ∀ x y, r y x ∨ x = y ∨ r x y := by
        intro x y
        rcases linear x y with xy | eq | yx
        · exact Or.inr (Or.inr xy)
        · exact Or.inr (Or.inl eq)
        · exact Or.inl yx
      obtain ⟨z, hz⟩ := existsBeyondBounds (fun x y => r y x)
        (fun x y z xy yz => step z y x yz xy) reverseLinear below upper
      exact ⟨z, fun _ ha => False.elim (List.not_mem_nil ha), hz⟩
    | cons a rest =>
      cases upper with
      | nil =>
        obtain ⟨z, hz⟩ := existsBeyondBounds r step linear above (a :: rest)
        exact ⟨z, hz, fun _ hb => False.elim (List.not_mem_nil hb)⟩
      | cons b more =>
        exact (eliminateFiniteInterval r step linear dense a b rest more).mpr comparisons

/-!
**Exercise.** A finite lower list contains a point a. The same point
occurs in the upper list. Show that no strict witness can exist, even if
the domain itself has no endpoints. This also explains why the weak
comparisons proposed in the preceding exercise are insufficient.

**Solution.** If there were a witness z, membership in the two lists
would give a before z and z before a. Their composition contradicts
irreflexivity at a.
-/

theorem noWitnessAtSharedBound {A : Type} (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (irrefl : ∀ x, ¬ r x x) (lower upper : List A)
    (a : A) (ha : a ∈ lower) (hb : a ∈ upper) :
    ¬ ∃ z, (∀ x ∈ lower, r x z) ∧ (∀ y ∈ upper, r z y) := by
  rintro ⟨z, left, right⟩
  exact irrefl a (step a z a (left a ha) (right a hb))

/-!
## Equalities determine the witness

Consider a conjunction that requires 2 < z, z = 4 and z < 7. The equality
tells us what to substitute for z. The resulting checks are 2 < 4 and 4 < 7.
Adding z = 5 makes the same substitution fail that equality. This argument
does not use density. Density becomes useful when inequalities leave
the choice of z open.

A normalized order clause records four kinds of requirements. A proposition
called the side condition records tests that do not involve the witness.
Three finite lists record the points that the witness must equal, precede,
or follow. All parameters have already been interpreted as elements of the
order. A witness satisfies the clause if the side condition is true, it equals
every prescribed point, it lies above all lower bounds, and it lies below all
upper bounds. Empty lists contribute no requirements.
-/

structure OrderClause (A : Type) where
  side : Prop
  pins : List A
  lower : List A
  upper : List A

def OrderClause.Holds {A : Type} (c : OrderClause A)
    (r : A → A → Prop) (z : A) : Prop :=
  c.side ∧ (∀ a ∈ c.pins, z = a) ∧
    (∀ a ∈ c.lower, r a z) ∧ (∀ b ∈ c.upper, r z b)

def OrderClause.Checks {A : Type} (c : OrderClause A)
    (r : A → A → Prop) : Prop :=
  match c.pins with
  | a :: _ => c.Holds r a
  | [] => c.side ∧ (∀ a ∈ c.lower, ∀ b ∈ c.upper, r a b)

/-!
**Theorem.** Under the hypotheses of the finite bounds theorem, a
normalized clause has a witness exactly when its checks hold. If the
list of equalities is nonempty, the checks substitute the first pinned
value throughout. Otherwise, the checks require the side condition and
all the lower-to-upper comparisons.

**Proof.** When there is a first pinned value a, every witness equals a
because a belongs to the list. Substituting that equality in the
hypothesis gives the checks. Conversely, if the checks hold, choose a.
With an empty list of equalities, no equation constrains the witness.
A witness gives the side condition and the pairwise comparisons via the
finite bounds theorem. Given the side condition and those comparisons,
the same theorem supplies a witness. The equality requirement is then
vacuous.
-/

theorem OrderClause.exists_iff_checks {A : Type} [Nonempty A]
    (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (above : ∀ x, ∃ y, r x y) (below : ∀ x, ∃ y, r y x)
    (c : OrderClause A) :
    (∃ z, c.Holds r z) ↔ c.Checks r := by
  unfold OrderClause.Checks
  cases pinsEq : c.pins with
  | nil =>
    have bounds := eliminateBounds r step linear dense above below c.lower c.upper
    constructor
    · rintro ⟨z, h⟩
      rcases h with ⟨side, _, left, right⟩
      exact ⟨side, bounds.mp ⟨z, left, right⟩⟩
    · rintro ⟨side, checks⟩
      obtain ⟨z, left, right⟩ := bounds.mpr checks
      refine ⟨z, side, ?_, left, right⟩
      intro a ha
      exact False.elim (List.not_mem_nil (pinsEq ▸ ha))
  | cons a rest =>
    constructor
    · rintro ⟨z, h⟩
      have mem : a ∈ c.pins := pinsEq.symm ▸ List.mem_cons_self
      have equal : z = a := h.2.1 a mem
      exact equal ▸ h
    · intro h
      exact ⟨a, h⟩

/-!
## Disjunctions of normalized clauses

Suppose one branch of a formula requires z = a and a second requires z = b.
The disjunction holds for some z whenever either branch has a witness.
The witnesses need not satisfy both branches. The same reasoning applies
to a finite list of normalized clauses.

**Corollary.** Some point satisfies a member of a finite list of normalized
order clauses if and only if some member passes its checks.

**Proof.** A point and the clause it satisfies give a successful check
for that very clause, by the previous theorem. Conversely choose a
clause whose checks succeed and apply the reverse implication to obtain
a witness for it. If the list is empty, neither side
can provide a clause.
-/

theorem exists_disjunction_iff_checks {A : Type} [Nonempty A]
    (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (above : ∀ x, ∃ y, r x y) (below : ∀ x, ∃ y, r y x)
    (clauses : List (OrderClause A)) :
    (∃ z, ∃ c ∈ clauses, c.Holds r z) ↔
    (∃ c ∈ clauses, c.Checks r) := by
  constructor
  · rintro ⟨z, c, hc, holds⟩
    exact ⟨c, hc, (OrderClause.exists_iff_checks r step linear dense above below c).mp
      ⟨z, holds⟩⟩
  · rintro ⟨c, hc, checks⟩
    obtain ⟨z, holds⟩ :=
      (OrderClause.exists_iff_checks r step linear dense above below c).mpr checks
    exact ⟨z, c, hc, holds⟩

/-!
**Exercise.** Two distinct points a and b both occur in the equality list
of one clause. Prove that the clause has no witness in any structure,
regardless of the comparison relation.

**Solution.** A witness would equal a and would also equal b. Reversing
the first equality and composing it with the second gives a = b, a
contradiction. No hypothesis about the comparison relation is used.
-/

theorem OrderClause.noWitnessOfDistinctPins {A : Type} (c : OrderClause A)
    (r : A → A → Prop) (a b : A)
    (ha : a ∈ c.pins) (hb : b ∈ c.pins) (different : a ≠ b) :
    ¬ ∃ z, c.Holds r z := by
  rintro ⟨z, h⟩
  exact different ((h.2.1 a ha).symm.trans (h.2.1 b hb))

/-!
## Types, saturation and counting

A complete one-type records the formulas in one variable, with parameters from a fixed set, true of a possible element in an elementary extension. Two elements have the same type if every such test agrees. A type is realized in a given structure if one of its elements passes exactly the recorded tests. In a saturated structure, types over small parameter sets have realizations already inside it. More precisely, for an infinite cardinal κ, one calls a structure κ-saturated when it realizes every complete one-type over subsets of size less than κ.

In the rationals the infinitely many conditions saying that the new element exceeds each integer are finitely satisfiable. No rational realizes them. By compactness with the elementary diagram there is an elementary extension containing such an element. The set of integer parameters is countable. This example obstructs saturation over countable parameter sets, while saying nothing against saturation over finite sets.

**Counting principle.** Suppose every profile in a family has a witness. If two profiles receive the same witness, then they agree at each test, since a test has one truth value at that witness. Extensionality makes the profiles equal. The lemma below concerns a chosen realization map. Asking whether such a map exists is a separate mathematical problem.
-/

theorem distinctProfiles {M I P : Type} (truth : I → M → Prop)
    (profile : P → I → Prop) (choose : P → M)
    (realizes : ∀ p i, truth i (choose p) ↔ profile p i)
    (separates : ∀ p q, (∀ i, profile p i ↔ profile q i) → p = q) :
    Function.Injective choose := by
  intro p q e
  apply separates
  intro i
  rw [← realizes, ← realizes, e]

/-!
**Exercise.** How many complete one-types are there over a countably infinite subset A in the pure equality theory of infinite sets? How does this compare with the rational order over all rational parameters?

**Hint.** Compare a new point with every named element. In an order, think about a cut.

**Solution.** In pure equality, eliminating a bound variable means either substituting a forced value or avoiding finitely many forbidden values. An infinite domain always permits the second choice. Thus a point is described completely by being one of the named elements or by being different from all of them. The last possibility is consistent by compactness. There are countably many types.

For the rational order, each irrational real defines a different cut of the rationals. Every finite set of its strict comparisons holds at some rational. Compactness of the elementary diagram supplies a realization in an elementary extension. Distinct cuts differ on a rational comparison. This gives at least continuum many types. There are only countably many formulas with rational parameters, so their sets number at most continuum many. This contrast is the starting point of stability theory. A complete theory in a countable language is called omega-stable if over each countable parameter set it has at most countably many complete one-types. The preceding calculations separate the two examples.
-/

end ModelTheoryWorkshop
