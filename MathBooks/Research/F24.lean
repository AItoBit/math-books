import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace F24

/-!
# Large-Scale Formalization

A maintainer changes the definition of a graph. Several hundred proofs still have exactly the same text. Which certificates can the maintainer safely carry over to tomorrow's build?

We will turn that question into two separate problems. The first is combinatorial. How far can an edit travel? The second is logical. Under which hypotheses does a certificate outside that region still certify the right thing? Keeping the questions separate makes it possible to audit a build rule independently of a particular compiler.

We assume familiarity with predicates and implication. A predicate on a type assigns a proposition to each of its elements. We represent a collection by its membership predicate, so inclusion means implication at every element. An inductively defined predicate is introduced by rules for building evidence. Induction examines how that evidence was built.

# 1. From edit to rebuild

Let D be a type of declarations. Write uses x y when checking x reads y. Read the arguments aloud before drawing any arrows. The information needed by a checker runs from y to x. A request to discover prerequisites travels in the opposite direction.

Mark the edited declarations red. If a declaration uses a red prerequisite, paint the declaration red too. A certificate of redness records a finite history, beginning with an edit and ending at the declaration under consideration. We call this predicate Affected.
-/

variable {D : Type} {uses : D → D → Prop} {edit : D → Prop}

inductive Affected (uses : D → D → Prop) (edit : D → Prop) : D → Prop
  | seed {x} : edit x → Affected uses edit x
  | step {x y} : uses x y → Affected uses edit y → Affected uses edit x

/-!
**Theorem 1.1 · Least propagation.** Let R contain every edit. Suppose that whenever x uses y and y belongs to R, x also belongs to R. Then every affected declaration belongs to R.

**Proof.** Inspect a history of redness by induction. A one-node history begins with an edit, so the first assumption places it in R. In the other case the last edge points from a user to its prerequisite. The shorter history places the prerequisite in R by induction. The second assumption now puts the user in R. No ranking of the declarations was used.
-/

theorem least (R : D → Prop) (base : ∀ x, edit x → R x)
    (closed : ∀ x y, uses x y → R y → R x) :
    ∀ x, Affected uses edit x → R x := by
  intro x h
  induction h with
  | seed e => exact base _ e
  | step edge _ ih => exact closed _ _ edge ih

/-!
**Exercise 1.2 · The clean boundary.** Call a declaration clean if it is unaffected. Prove that a clean declaration is unedited and all its immediate prerequisites are clean. Give a direct argument that remains valid in the presence of cycles.

**Solution.** An edit at the declaration would itself supply a forbidden history. For a prerequisite, assume a history reaching it. Extend that finite history by the given edge. This reaches the clean declaration, a contradiction. Nothing in this construction requires following a cycle until it terminates.
-/

theorem boundary (x : D) (clean : ¬ Affected uses edit x) :
    ¬ edit x ∧ ∀ y, uses x y → ¬ Affected uses edit y := by
  exact ⟨fun e => clean (.seed e), fun _ edge h => clean (.step edge h)⟩


/-!
# 2. What a clean certificate needs

A graph only says which information can travel. We now specify what must be true of the checker for a clean certificate to remain meaningful. Imagine assigning each declaration a value of type V. This might be a statement together with its elaborated body. Choose a notion of equality for which reuse is actually justified. Displayed names alone would be a poor choice.

Write old and fresh for two assignments. Assume local agreement. At an unedited declaration, agreement of the two assignments on every immediate prerequisite forces agreement at the declaration. This is a contract to be justified for the checker being modeled. In particular an unrecorded dependence on an option or a generated instance could invalidate the contract.

A rank assigns a natural number to every declaration. Require that every edge to a prerequisite strictly lowers rank. This supplies the induction that the propagation argument in Chapter 1 did not need.
-/

variable {V : Type}

def Local (uses : D → D → Prop) (edit : D → Prop)
    (old fresh : D → V) : Prop :=
  ∀ x, ¬ edit x → (∀ y, uses x y → old y = fresh y) → old x = fresh x

def Ranked (uses : D → D → Prop) (r : D → Nat) : Prop :=
  ∀ x y, uses x y → r y < r x

/-!
**Theorem 2.1 · Reuse under a local contract.** Given a ranking and local agreement, the old and fresh assignments agree at every clean declaration.

**Proof.** Use strong induction on the rank of the declaration under inspection. Keep its name free, since many declarations may have the same rank. By the clean boundary exercise the declaration is unedited and all its prerequisites are clean. A prerequisite has smaller rank, so the induction hypothesis gives agreement there. Apply the local contract. At rank zero there can be no smaller natural rank, so the same argument also covers leaves.
-/

theorem reuse (old fresh : D → V) (r : D → Nat) (order : Ranked uses r)
    (contract : Local uses edit old fresh) (x : D)
    (clean : ¬ Affected uses edit x) : old x = fresh x := by
  generalize eq : r x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨stable, below⟩ := boundary x clean
    apply contract x stable
    intro y edge
    have lt := order x y edge
    rw [eq] at lt
    exact ih (r y) lt y (below y edge) rfl

/-!
**Exercise 2.2 · Circular reassurance.** Construct a one-node graph with no edits and a local contract in which a clean node has different old and fresh Boolean values. Identify the precise failure of the rank assumption.

**Solution.** Give the unique node an edge to itself. Use false for its old value and true for its fresh value. The local contract asks us to conclude agreement given agreement at all prerequisites. One prerequisite is the node itself, so the assumption already supplies the conclusion. No history can start, by least propagation applied to the empty collection. Finally a rank would have to be strictly less than itself.
-/

theorem circular :
    ∃ (u : Unit → Unit → Prop) (e : Unit → Prop) (f g : Unit → Bool),
      (∀ x, ¬ e x) ∧ Local u e f g ∧ ¬ Affected u e () ∧
      f () ≠ g () ∧ ¬ ∃ r, Ranked u r := by
  refine ⟨fun _ _ => True, fun _ => False, fun _ => false, fun _ => true,
    fun _ h => h, ?_, ?_, by decide, ?_⟩
  · intro x _ all
    exact all x trivial
  · intro h
    exact least (fun _ => False) (fun _ z => z) (fun _ _ _ z => z) () h
  · rintro ⟨r, hr⟩
    exact Nat.lt_irrefl _ (hr () () trivial)

/-!
# 3. A finite rebuild schedule

A history is good evidence for one red node. A scheduler wants the whole red region. Start with edits at round zero. At each subsequent round keep the marks already obtained and add every user of a marked prerequisite. We describe rounds by predicates to avoid committing to a particular representation of finite sets.

Two obligations have different logical shapes. Soundness asks whether any mark is spurious. Completeness asks whether waiting long enough will reveal every justified mark. For the latter we want an explicit stopping rule, so we return to the rank from Chapter 2.
-/

def marked (uses : D → D → Prop) (edit : D → Prop) : Nat → D → Prop
  | 0, x => edit x
  | n+1, x => marked uses edit n x ∨
      ∃ y, uses x y ∧ marked uses edit n y

/-!
**Proposition 3.1 · No spurious marks.** At any round, every marked node is affected, even without a ranking.

**Proof.** Induct on the round. Every initial mark is an edit and thus a seed. An inherited mark already has a history by induction. For a new mark, induction supplies a history for its prerequisite, to which we append the edge witnessing the new mark.
-/

theorem sound (n : Nat) (x : D) :
    marked uses edit n x → Affected uses edit x := by
  induction n generalizing x with
  | zero => exact fun h => .seed h
  | succ n ih =>
    rintro (old | ⟨y, edge, prev⟩)
    · exact ih _ old
    · exact .step edge (ih y prev)

/-!
**Theorem 3.2 · The rank deadline.** If r ranks the edges, then at every node whose rank is at most the round number, being marked is equivalent to being affected.

**Proof.** Soundness supplies one direction. For the other, induct on the history, allowing the deadline to vary. A seed persists through all rounds by induction on the round, using the option to retain an old mark. For a final edge, rank strictly decreases along that edge, so the deadline cannot be zero. The predecessor of the deadline still bounds the rank of the prerequisite. Apply the history induction there and use the edge in the last round.
-/

theorem deadline (r : D → Nat) (order : Ranked uses r)
    (n : Nat) (x : D) (limit : r x ≤ n) :
    marked uses edit n x ↔ Affected uses edit x := by
  refine ⟨sound n x, ?_⟩
  intro h
  induction h generalizing n with
  | seed e =>
    clear limit
    induction n with
    | zero => exact e
    | succ n ih => exact Or.inl ih
  | step edge _ ih =>
    have lt := order _ _ edge
    cases n with
    | zero => omega
    | succ n => exact Or.inr ⟨_, edge, ih n (by omega)⟩

/-!
**Exercise 3.3 · A shortcut that misses a client.** On the natural numbers let a user depend exactly on its immediate predecessor, with zero having no dependency. Edit only zero. Exhibit a declaration that is clean according to a one-round test but affected according to the history definition.

**Solution.** Take two. It was not edited and its only prerequisite is one, which was not edited either. Nevertheless the seed at zero reaches one and then two. In the calculation the equation defining an edge is oriented with the user on the left. Reversing it would describe an entirely different rebuild.
-/

theorem missed :
    let u := fun x y : Nat => x = y+1
    let e := fun x : Nat => x = 0
    ¬ marked u e 1 2 ∧ Affected u e 2 := by
  constructor
  · rintro (h | ⟨y, he, hy⟩)
    · change 2 = 0 at h
      omega
    · change 2 = y+1 at he
      change y = 0 at hy
      omega
  · exact .step (y := 1) rfl (.step (y := 0) rfl (.seed rfl))


/-!
# 4. Auditing a conservative dependency graph

The previous proofs used a single relation. In practice one graph might come from a hand inspection of a proof and another from a build tool that tracks imports at file granularity. The larger graph may include many edges that do no work in a particular proof. Must we trust it to be exact?

Let small record the actual dependencies, and big the ones reported by a scanner. A conservative scanner reports at least the actual dependencies. Think of the extra edges as an insurance cost measured in needless recompilations.

**Theorem 4.1 · Simulation of histories.** Suppose every edge of small occurs in big. For the same edits, every declaration affected according to small is affected according to big.

**Proof.** Regard the set affected in the larger graph as a candidate collection in the least propagation theorem. It contains the edits by the seed rule. For each small edge, obtain its large counterpart and extend the large history of the prerequisite. This proves the closure needed for least propagation. Even cycles introduced by a scanner are harmless for this inclusion.
-/

theorem simulate (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (x : D) :
    Affected small edit x → Affected big edit x := by
  apply least (Affected big edit) _ _ x
  · intro y changed
    exact .seed changed
  · intro y z edge prev
    exact .step (covers y z edge) prev

/-!
**Corollary 4.2 · Safe overestimation.** Assume that the actual graph is ranked and satisfies the local contract for the old and fresh assignments. If the scanner is conservative and a node is clean according to the scanner, then its two values agree. No ranking of the reported graph is required.

**Proof.** An actual history at the node would produce a reported history by simulation. The scanner's cleanliness excludes that possibility. Use the reuse theorem with the actual graph, where the rank and contract are available. Notice which graph each hypothesis concerns. Requiring a rank on the conservative graph might reject useful scanners.
-/

theorem conservative (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (r : D → Nat)
    (hr : Ranked small r) (old fresh : D → V)
    (ok : Local small edit old fresh) (x : D)
    (clean : ¬ Affected big edit x) : old x = fresh x := by
  apply reuse old fresh r hr ok x
  exact fun h => clean (simulate small big covers x h)

/-!
**Exercise 4.3 · The cost of one extra edge.** Use two declarations labeled false and true. Edit only false. Construct a conservative graph with exactly one extra edge that marks true even though the actual graph leaves it clean.

**Solution.** Choose the actual graph with no edges. Report just that true uses false. Containment is vacuous. The edited set is already closed for the empty graph, so by least propagation any actual history reaching true would assert that true is false. In the reported graph append the extra edge to the seed at false. This explicitly separates the two affected regions.
-/

theorem extra :
    let e := fun x : Bool => x = false
    let u := fun _ _ : Bool => False
    let v := fun x y : Bool => x = true ∧ y = false
    (∀ x y, u x y → v x y) ∧ ¬ Affected u e true ∧ Affected v e true := by
  refine ⟨fun _ _ h => h.elim, ?_, .step (y := false) ⟨rfl,rfl⟩ (.seed rfl)⟩
  intro h
  have conflict := least (fun x => x = false) (fun _ z => z)
    (fun _ _ edge _ => False.elim edge) true h
  cases conflict


/-!
# 5. Combining independent edits

Two teams change different parts of a library. Each has computed the consequences of its edits against yesterday's dependency graph. May the release engineer take the union of the two reports? The phrase against yesterday's graph is doing real work. First we will insist that both analyses and the combined analysis use one fixed graph.

The union of two predicates holds at a node when at least one predicate holds there. An edit need not have a unique owner. If both teams changed a declaration, that declaration belongs to both seed sets.

**Theorem 5.1 · Union of reports.** For a fixed dependency relation and any two edit predicates, a declaration is affected by their union exactly when it is affected by at least one of the two edits separately.

**Proof.** For the forward direction induct on the combined history. At its seed, inspect the disjunction and assign the history to the indicated team. For an extension, extend the history of whichever team the induction supplied. Conversely, take a history from either team. Each of its seeds also belongs to the combined set and all its steps are legal there. Least propagation applied to each team separately embeds its report into the combined one.
-/

theorem reports (u : D → D → Prop) (e f : D → Prop) (x : D) :
    Affected u (fun y => e y ∨ f y) x ↔ Affected u e x ∨ Affected u f x := by
  constructor
  · intro h
    induction h with
    | seed change =>
      cases change with
      | inl a => exact Or.inl (.seed a)
      | inr b => exact Or.inr (.seed b)
    | step edge _ ih =>
      exact ih.imp (fun a => .step edge a) (fun b => .step edge b)
  · rintro (h | h)
    · exact least _ (fun _ a => .seed (Or.inl a))
        (fun _ _ edge prev => .step edge prev) x h
    · exact least _ (fun _ b => .seed (Or.inr b))
        (fun _ _ edge prev => .step edge prev) x h

/-!
**Proposition 5.2 · Restarting at the report.** On the same graph, starting a new propagation with all affected nodes as seeds gives exactly the original affected region.

**Proof.** The old region contains every new seed by the definition of the new seed set. It is closed under every edge by the extension rule. Least propagation bounds the restarted report by the old one. Conversely any old history now counts as a seed, which gives the reverse inclusion immediately.
-/

theorem restart (u : D → D → Prop) (e : D → Prop) (x : D) :
    Affected u (Affected u e) x ↔ Affected u e x := by
  constructor
  · exact least _ (fun _ h => h) (fun _ _ edge h => .step edge h) x
  · exact fun h => .seed h

/-!
**Exercise 5.3 · The graph changes too.** Give two graphs on the natural numbers with the same single edit at zero. Find a node missed by both separate reports and reached when the edge relations are united.

**Solution.** In the first graph only one uses zero. In the second only two uses one. The collection of numbers at most one is closed for the first graph and contains zero. For the second graph the singleton zero is closed, because its sole edge requires a marked one. Least propagation excludes two from each separate report. In the union start at zero, extend through the first edge to one and then through the second to two. The combined history switches graphs halfway along the path. This is exactly what a union of reports computed on different graphs can miss.
-/

theorem mixed :
    let u := fun x y : Nat => x = 1 ∧ y = 0
    let v := fun x y : Nat => x = 2 ∧ y = 1
    let e := fun x : Nat => x = 0
    ¬ Affected u e 2 ∧ ¬ Affected v e 2 ∧
      Affected (fun x y => u x y ∨ v x y) e 2 := by
  intro u v e
  constructor
  · intro h
    have bound := least (fun x => x ≤ 1)
      (fun x (hx : x = 0) => by omega)
      (fun x y (edge : u x y) _ => Nat.le_of_eq edge.1) 2 h
    omega
  constructor
  · intro h
    have eq := least e (fun _ hx => hx)
      (fun _ y (edge : v _ y) (hy : y = 0) =>
        False.elim (Nat.zero_ne_one (hy.symm.trans edge.2))) 2 h
    change 2 = 0 at eq
    omega
  · exact .step (y := 1) (.inr ⟨rfl,rfl⟩)
      (.step (y := 0) (.inl ⟨rfl,rfl⟩) (.seed rfl))

end F24
