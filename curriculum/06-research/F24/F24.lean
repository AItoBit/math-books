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

## The morning after a change

Suppose that the graph in the opening question describes a complex of abelian groups. You have replaced an explicit quotient by a shorter definition imported from a library. All the old representatives still make sense. The first broken proof is two folders away. It once closed by computation, because applying the old map to a class reduced to the class of the image. The new map has a theorem saying exactly that. Invoking the theorem repairs the proof. Why did a change that preserved the mathematics break the development?

There are several legitimate things one can ask to keep. A client may require equality of values, the existence of an isomorphism, a particular reduction by the elaborator, or merely the truth of a proposition. Put one of these requirements in writing before starting the change. Later we will build the quotient in this example and discover where to put its computation rule.

Our unit of study is a project whose authors must divide work before they know the final proof. You will design the vocabulary for other people's theorems, construct evidence that a program can check, revise a representation while preserving a body of results and decide what a successful build entitles a reviewer to conclude. Scale enters through the number and variety of clients that must survive each choice. We will use examples small enough to break on purpose.

## Preparation and routes

This is volume F24 of the research curriculum. From F7, Type Theory, bring dependent functions, inductive families and the distinction between a proposition and evidence for it. From A10, Homological Algebra, bring the picture of two consecutive differentials, the equation saying their composite vanishes, and the distinction between cycles and classes. The final project works in one degree at a time. It gives the necessary definitions afresh.

**The build engineer.** Begin with Chapters 1 through 5. Use a pencil of a second color for the deliberately coarse graph in Chapter 4. Chapters 6 through 18 develop exact provenance, the cost of aggregation, executable propagation and conditions for stopping at an interface. Keep a list of every place where the model assumes that the recorded inputs suffice.

**The library author.** Read Chapters 19 through 34 with two columns in your notes. On the left put the operations a client needs. On the right put the data the implementation happens to store. When a proof uses a fact from the second column, try to replace it by a law from the first.

**The automation author.** Chapters 35 through 50 develop a checker for expressions with a multiplication and a unit. Copy a small expression and work out its normal form before reading the proof. Whenever two computations agree, ask exactly how the agreement becomes a theorem about an arbitrary interpretation.

**The maintainer.** Chapters 51 through 66 study the integration of contributions. Read the final project after those chapters. Chapters 67 through 81 investigate the behavior of instances, simplification and composition conventions. Chapters 82 through 89 return to the mathematics of the quotient. A multi-file build experiment and case studies conclude the course.

## Reading a declaration

The Lean code is part of the text. Each numbered claim comes with a mathematical argument and a declaration. In the code, a parameter in braces can usually be inferred from later inputs. A colon gives a type. A double arrow inside a function expression separates inputs from an output. A single arrow in a proposition expresses implication. Read an expression such as f x y as first applying f to x and then applying the result to y.

To follow a tactic proof, keep track of what remains to be built. The command intro names an arbitrary input or an assumption. The command apply uses the conclusion of a rule and leaves its missing premises to prove. The command exact supplies a complete term. Angle brackets group witnesses or fields. A dot before a constructor lets Lean infer the datatype from the goal. In a proof by cases each bullet or named branch receives its own local evidence.

A rewrite replaces equals. Reflexivity, written rfl, also sees through computations allowed by definitional equality. A case split can expose the computation that was blocked on an unknown input. The tactic omega solves elementary linear arithmetic goals over integers and naturals. A decision procedure used in a proof still has to produce evidence accepted by the checker.

For the exercises, cover the solution and start by writing the type of the object you intend to supply. For a counterexample, specify the smallest domain that permits the claimed failure and test every premise. For an induction, write the claim for the smaller object, including the variables it still quantifies over. Most difficult repairs in the first part amount to strengthening this line.

## What the build measures

The formal development uses Lean 4.36.0 and its standard library. To run the whole file with that toolchain, save the source as F24.lean and run lean F24.lean in its directory. To examine a shorter prefix, stop at the end of a declaration and close the open sections and namespace. The print edition gathers the preamble just below. The remaining code follows the order of the source.

The checks concern the displayed propositions about specified models. A theorem with a local agreement premise is useful precisely because it identifies an obligation for a particular implementation. Building this book cannot establish that obligation for every compiler. The investigation in Chapter 18 distinguishes the dependencies we can observe in a checked term from information used in finding the term.

# 1. From edit to rebuild

Let D be a type of declarations. Write uses x y when checking x reads y. Read the arguments aloud before drawing any arrows. The information needed by a checker runs from y to x. A request to discover prerequisites travels in the opposite direction.

**Figure 1 · Reading an edge.** A change at the definition can reach the final proof by two different intermediate results. Arrows point from a prerequisite to a user throughout this picture.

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

**Figure 5 · Switching graphs.** Reading left to right gives the history missing from both individual analyses of Exercise 5.3. Each edge label names the graph that contributed it.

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

/-!
# 6. Which edit reached this proof?

A release log says that a proof of exactness must be checked again. Its owner wants to know whom to consult. Yesterday the team edited a definition of a kernel, an instance for a quotient and a documentation string. The union theorem says how to combine two reports. A more informative report keeps track of the starting point of each history, even if the family of possible edits has no finite enumeration.

Fix a prerequisite relation throughout this chapter. A route from s to x means a history reaching x when s is the only seed. We will write the endpoints in chronological order. This is the reverse of the argument order of the dependency relation. A route may have length zero.
-/

def Route (u : D → D → Prop) (s x : D) : Prop :=
  Affected u (fun y => y = s) x

/-!
**Lemma 6.1 · Splicing histories.** If s has been affected and there is a route from s to x, then x has been affected.

**Proof.** Regard the report for the actual edits as a candidate bound on the report for the singleton. Its seed obligation is exactly the supplied history at s after substituting the singleton equality. Its propagation obligation is the extension rule. Least propagation finishes the argument. The spliced history need not remember how many times it visited s.
-/

theorem splice {s x : D} (start : Affected uses edit s)
    (path : Route uses s x) : Affected uses edit x := by
  exact least _ (fun _ eq => eq.symm ▸ start)
    (fun _ _ edge h => .step edge h) x path

/-!
**Theorem 6.2 · Provenance.** A declaration is affected exactly when there exists an edited declaration with a route to it.

**Proof.** Follow the construction of a history. At a seed, choose that seed and use the empty route. An extension retains the original witness and lengthens its route by one edge. Conversely, begin with the single edit supplied by a witness and splice on its route by Lemma 6.1.

The existential is in the proposition universe. This proof establishes that an explanation exists. To display an explanation to a user we would need a procedure that returns data, for instance a search recording parent pointers. The type of this theorem makes no latency promise for such a search.
-/

theorem origin (x : D) :
    Affected uses edit x ↔ ∃ s, edit s ∧ Route uses s x := by
  constructor
  · intro h
    induction h with
    | seed e => exact ⟨_, e, .seed rfl⟩
    | step edge _ ih =>
      obtain ⟨s, e, path⟩ := ih
      exact ⟨s, e, .step edge path⟩
  · rintro ⟨s, e, path⟩
    exact splice (.seed e) path

/-!
## A report indexed by contributors

Let an index i name a contributor or a commit. The predicate edits i may have arbitrary overlap with edits j. Combining them means granting seed status to any declaration for which some index claims an edit. Recording a set of origins keeps a useful distinction between two ways of accounting for work. One file may contribute to several teams' reports while requiring only one rebuild.

**Corollary 6.3 · Arbitrary unions.** For any family of edit predicates, a node is affected by the combined edits if and only if some member of the family affects that node.

**Proof.** Extract the starting node and route from the combined history. The starting node has an owner. Pair the same route with that owner's seed and apply the reverse implication of provenance. Conversely, extract a seed and route from the individual history and use the given owner as evidence for the combined seed. If the index type is empty, neither side can produce its required witness.
-/

theorem manyReports {I : Type} (u : D → D → Prop)
    (edits : I → D → Prop) (x : D) :
    Affected u (fun s => ∃ i, edits i s) x ↔
      ∃ i, Affected u (edits i) x := by
  constructor
  · intro h
    obtain ⟨s, ⟨i, e⟩, p⟩ := (origin x).mp h
    exact ⟨i, (origin x).mpr ⟨s, e, p⟩⟩
  · rintro ⟨i, h⟩
    obtain ⟨s, e, p⟩ := (origin x).mp h
    exact (origin x).mpr ⟨s, ⟨i, e⟩, p⟩

/-!
**Exercise 6.4 · Two owners.** Can the same argument be used for an intersection? Construct disjoint seeds whose individual reports intersect. Exhibit a particular declaration in the intersection and exclude it from the report for the common seeds.

**Solution.** Use two nodes. Let true read false. The left team edits false, and the right team edits true. Both affect true, one by extension and one immediately. To rule out every possible explanation from a common seed, use provenance. Its starting point would have to be both Boolean values. This also rules out explanations that might wander through additional edges.
-/

theorem twoOwners :
    let u := fun x y : Bool => x = true ∧ y = false
    let a := fun x : Bool => x = false
    let b := fun x : Bool => x = true
    Affected u a true ∧ Affected u b true ∧
      ¬ Affected u (fun x => a x ∧ b x) true := by
  intro u a b
  refine ⟨.step (y := false) ⟨rfl, rfl⟩ (.seed rfl),
    .seed rfl, ?_⟩
  intro h
  obtain ⟨s, ⟨ha, hb⟩, _⟩ := (origin true).mp h
  exact Bool.false_ne_true ((Eq.symm ha).trans hb)

/-!
# 7. A build for one client

A contributor wants to run the proof of a single theorem before lunch. The full propagation report includes every importer in the library. Intersecting it with a list of requested outputs is tempting. But to rebuild a requested output one may first have to repair a prerequisite which the contributor never named.

Let the demand of a target t consist of all declarations with a route to t. A zero-length route includes t itself. Demand is closed toward prerequisites. The affected region is closed toward users. Drawing both regions on the same diagram suggests that their intersection, sometimes called a slice, is a useful unit for review.
-/

def Slice (u : D → D → Prop) (e : D → Prop) (t x : D) :=
  Affected u e x ∧ Route u x t

/-!
**Lemma 7.1 · Chaining demands.** If z is demanded by y and y is demanded by t, then z is demanded by t.

**Proof.** Use z as the sole edit. The first route is then exactly the history needed to start the second. Apply splicing. The middle node need not be an edit in the original project.
-/

theorem chainRoute {z y t : D} (a : Route uses z y)
    (b : Route uses y t) : Route uses z t :=
  splice a b

/-!
**Proposition 7.2 · The edge of the slice.** If x is in the slice for t and x reads y, then y is demanded by t. Moreover y belongs to the slice if and only if it is affected.

**Proof.** Start the one-edge route at y and end at x. Continue from x to t using the demand component of the given membership. This gives the first claim. Projecting the first component of slice membership always yields affectedness. Conversely pair affectedness with the route just constructed.
-/

theorem sliceEdge {x y t : D} (h : Slice uses edit t x)
    (edge : uses x y) :
    Route uses y t ∧ (Slice uses edit t y ↔ Affected uses edit y) := by
  have p : Route uses y t :=
    chainRoute (.step edge (.seed rfl)) h.2
  exact ⟨p, fun k => k.1, fun k => ⟨k, p⟩⟩

/-!
## Filter early or filter late

A machine looking for affected targets might spend most of its time scanning generated material in unrelated branches of the import hierarchy. It can discard any edit outside demand before propagating. It can do even better and restrict the graph traversed during propagation. To see the precise extra condition, require the user endpoint of each traversed edge to lie in demand. The prerequisite endpoint will follow by the same one-edge argument.
-/

def withinDemand (u : D → D → Prop) (t x y : D) :=
  u x y ∧ Route u x t

/-!
**Theorem 7.3 · Exact pruning.** Restrict the edits to demand and replace the graph by the restricted edges just defined. The resulting report is exactly the slice for t at every node.

**Proof.** Induct on a restricted history. A seed already supplies both a real edit and a route to t. On extension, project the edge to extend the real history and take the new route from its second component. Conversely induct on the real history with a promise of demand at its endpoint. The promise accompanies an edit immediately. For a last edge from the user to a prerequisite, prepend this edge to the promised route to obtain the demand needed by the induction hypothesis. Extend the restricted history with the original promise at the user.

The order of the last two introductions matters in the code. The promise has to change as the induction moves to the prerequisite. Leaving it to the right of an arrow makes the induction hypothesis a function awaiting that promise.
-/

theorem prune (t x : D) :
    Affected (withinDemand uses t)
      (fun a => edit a ∧ Route uses a t) x ↔ Slice uses edit t x := by
  constructor
  · intro h
    induction h with
    | seed e => exact ⟨.seed e.1, e.2⟩
    | step edge _ ih => exact ⟨.step edge.1 ih.1, edge.2⟩
  · rintro ⟨h, p⟩
    revert p
    induction h with
    | seed e => exact fun q => .seed ⟨e, q⟩
    | step edge _ ih =>
      intro q
      have r := chainRoute (.step edge (.seed rfl)) q
      exact .step ⟨edge, q⟩ (ih r)

/-!
**Exercise 7.4 · A cheaper boundary.** Assume the ranking and agreement contract of Chapter 2. Show that any immediate prerequisite outside the slice of a member has equal old and fresh values. Do this without testing all the edits again.

**Solution.** Supply the node, its slice membership and the edge to Proposition 7.2. Affectedness of the prerequisite would put it inside the slice by the reverse implication. Its exclusion thus proves cleanliness, precisely the input missing from the reuse theorem.
-/

theorem sliceReuse (old fresh : D → V) (r : D → Nat)
    (ord : Ranked uses r) (ok : Local uses edit old fresh)
    {t x y : D} (h : Slice uses edit t x) (a : uses x y)
    (outside : ¬ Slice uses edit t y) : old y = fresh y := by
  exact reuse old fresh r ord ok y
    (fun dirty => outside ((sliceEdge h a).2.mpr dirty))
/-!
# 8. Files as an abstraction

A build system may see only files. Suppose the declarations of a homology library have been divided among several files. One develops complexes, another treats kernels and images, and a third defines induced maps. Moving a lemma from the second file to the first changes this division even if every proof term stays the same.

**Figure 8 · Projection to files.** An edge from a user to its prerequisite induces an import between their files. Both vertical arrows apply the file assignment.

Write file x for the file containing declaration x. Two declarations can have the same image. There may even be an empty file. The smallest literal projection of an edge relation places an edge from A to B when some declaration in A uses some declaration in B. It retains edges within a file. We must deal explicitly with the self-loops this convention introduces.
-/

variable {F : Type}

def Project (file : D → F) (p : D → Prop) (a : F) :=
  ∃ x, file x = a ∧ p x

def Imports (file : D → F) (u : D → D → Prop) (a b : F) :=
  ∃ x y, file x = a ∧ file y = b ∧ u x y

/-!
**Theorem 8.1 · The file bound.** Every affected declaration lies in a file affected by the projected edits and edges.

**Proof.** At an edit, the edited declaration itself witnesses that its file is edited. For an extension, use the two actual endpoints as the witnesses for the projected edge. The induction hypothesis already provides the report at the prerequisite file. This works equally well when the two files coincide.
-/

theorem liftFile (file : D → F) (x : D) (h : Affected uses edit x) :
    Affected (Imports file uses) (Project file edit) (file x) := by
  induction h with
  | seed e => exact .seed ⟨_, rfl, e⟩
  | step edge _ ih => exact .step ⟨_, _, rfl, rfl, edge⟩ ih

/-!
**Corollary 8.2 · A negative answer.** Under the declaration ranking and local contract, if a file is clean in the projected analysis then old and fresh values agree on every member.

**Proof.** Choose a member. Any declaration history would project by Theorem 8.1. Replace its final file by the specified file using the membership equality. Cleanliness rules out the result, so the declaration reuse theorem applies. In particular there was no need to invent a rank on files.
-/

theorem fileClean (file : D → F) (a : F) (r : D → Nat)
    (ord : Ranked uses r) (old fresh : D → V)
    (ok : Local uses edit old fresh)
    (clean : ¬ Affected (Imports file uses) (Project file edit) a)
    (x : D) (atFile : file x = a) : old x = fresh x := by
  apply reuse old fresh r ord ok x
  exact fun h => clean (atFile ▸ liftFile file x h)

/-!
## Erasing an internal edge

The projection describes dependencies between declarations even when they are checked together. A file scheduler usually wants to remove self-edges. To prove the operation harmless, compare the sets of histories they can explain. Deleting repeated visits at a single vertex should preserve reachability, but a traversal with a fixed count of edges would be more delicate.

**Proposition 8.3 · Loop erasure.** If equality on the domain can be decided, then discarding all self-edges leaves the affected predicate unchanged.

**Proof.** The reduced graph embeds into the full one by forgetting the inequality. In the other direction induct on a full history. Keep the seed. If the final user and prerequisite coincide, transport the shorter result along that equality. Otherwise the last edge survives the deletion, so extend the shorter result. A decision on equality lets us make this split for every edge.
-/

theorem eraseLoops [DecidableEq D] (u : D → D → Prop)
    (e : D → Prop) (x : D) :
    Affected (fun a b => u a b ∧ a ≠ b) e x ↔ Affected u e x := by
  constructor
  · exact simulate _ u (fun _ _ h => h.1) x
  · intro h
    induction h with
    | seed change => exact .seed change
    | @step a b edge _ ih =>
      by_cases eq : a = b
      · exact eq.symm ▸ ih
      · exact .step ⟨edge, eq⟩ ih

/-!
**Exercise 8.4 · Two files in a cycle.** Take declarations numbered by natural numbers, each successor reading its predecessor. Group by parity. Exhibit two opposite projected edges and show that even after removing self-edges no strict file ranking is possible. Check that the original graph does admit a rank.

**Solution.** Use each number as its own rank. The edge from one to zero gives the edge from odd to even. The edge from two to one gives the reverse. Both survive loop erasure. A proposed rank would place each strictly below the other. Transitivity gives a number below itself. A file boundary introduced in this manner would have to be changed before it could serve as a strict import order.
-/

theorem crossFiles :
    let u := fun x y : Nat => x = y + 1
    let f := fun x : Nat => x % 2
    Ranked u id ∧ ¬ ∃ r,
      Ranked (fun a b => Imports f u a b ∧ a ≠ b) r := by
  intro u f
  constructor
  · intro x y edge
    change x = y + 1 at edge
    change y < x
    omega
  · rintro ⟨r, h⟩
    have a := h 1 0 ⟨⟨1, 0, rfl, rfl, rfl⟩, by decide⟩
    have b := h 0 1 ⟨⟨2, 1, rfl, rfl, rfl⟩, by decide⟩
    exact Nat.lt_irrefl _ (Nat.lt_trans a b)

/-!
# 9. Recovering precision after grouping

Suppose file B contains an affected declaration and A is a user file. Some declaration of A reads a declaration of B. Can we exhibit an affected declaration in A? There are two existential witnesses in B. One is affected and one is read. They need not be the same. It is possible for A to be clean at every declaration.

A sufficient remedy is a uniformity condition. Say that a report is saturated when membership depends only on the file. If the report on declarations has this property, then the two witnesses in B can exchange the only evidence that matters. This observation gives us a converse to the file bound.
-/

def Saturated (f : D → F) (p : D → Prop) :=
  ∀ x y, f x = f y → p x → p y

/-!
**Lemma 9.1 · Recovering a member.** For a saturated predicate p, projecting it onto files and testing the file of x gives exactly p x.

**Proof.** Unpack a witness y from the projection. Its file agrees with the file of x, so saturation moves the proof from y to x. In reverse, x supplies its own witness. No surjectivity assumption on the file assignment occurs.
-/

theorem recoverMember (f : D → F) (p : D → Prop)
    (h : Saturated f p) (x : D) : Project f p (f x) ↔ p x := by
  constructor
  · rintro ⟨y, eq, hy⟩
    exact h y x eq hy
  · exact fun hx => ⟨x, rfl, hx⟩

/-!
**Theorem 9.2 · Exactness criterion.** Every file prediction at the file of a declaration implies actual affectedness of that declaration if and only if the actual report is saturated.

**Proof.** Assume the implication. Given an affected x and a file equality, project the history at x and use the equality to move it to the other file. Apply the implication at the other declaration. Conversely suppose the actual report saturated. First prove by least propagation that each affected file contains an affected member. An edited file contains its edit. For an edge use saturation to transfer the affectedness of the member found in the prerequisite file to the particular prerequisite in the edge. Extend and return the resulting user. Lemma 9.1 turns this file-level witness back into the desired individual result.
-/

theorem exactFiles (f : D → F) (u : D → D → Prop) (e : D → Prop) :
    (∀ x, Affected (Imports f u) (Project f e) (f x) →
      Affected u e x) ↔ Saturated f (Affected u e) := by
  constructor
  · intro ok x y eq hx
    exact ok y (eq ▸ liftFile f x hx)
  · intro sat x h
    apply (recoverMember f _ sat x).mp
    refine least _ ?_ ?_ _ h
    · rintro a ⟨y, hy, ey⟩
      exact ⟨y, hy, .seed ey⟩
    · rintro a b ⟨i, j, hi, hj, edge⟩ ⟨k, hk, old⟩
      exact ⟨i, hi, .step edge (sat k j (hk.trans hj.symm) old)⟩

/-!
## A static test

The criterion is useful for explaining a run, but it mentions precisely the fine report one hoped to avoid computing. To test a partition once for all edits, seek a condition stated only in terms of the underlying graph.

**Proposition 9.3 · Uniformity for all edits.** A file assignment makes the affected predicate saturated for every edit set if and only if there is a route from x to y whenever x and y lie in the same file.

**Proof.** Take the edit set consisting of x. Saturation moves its one-node history to y, which is exactly a route from x to y. Conversely, any history at x can be extended by the promised route to y. The condition quantifies over ordered pairs and therefore permits travel in either direction.
-/

theorem allSaturated (f : D → F) (u : D → D → Prop) :
    (∀ e, Saturated f (Affected u e)) ↔
      ∀ x y, f x = f y → Route u x y := by
  constructor
  · intro h x y eq
    exact h (fun z => z = x) x y eq (.seed rfl)
  · intro h e x y eq hx
    exact splice hx (h x y eq)

/-!
**Exercise 9.4 · A severe restriction.** Prove that on a ranked graph a partition satisfying Proposition 9.3 can put only equal declarations together. Begin by proving that along any route either the endpoints are equal or the rank strictly increases.

**Solution.** Induct on the history defining the route. A seed is the starting point. At an extension, the direct rank inequality gives the result when the previous endpoint equals the starting point, and transitivity gives it otherwise. For two members of one file, apply this observation in both directions. If neither comparison gives equality, compose the two strict inequalities to contradict irreflexivity. This result concerns exactness for arbitrary single-declaration edits. Teams that always invalidate a whole file are asking a different question.
-/

theorem singletonFiles (f : D → F) (r : D → Nat)
    (ord : Ranked uses r) (ok : ∀ e, Saturated f (Affected uses e))
    (x y : D) (same : f x = f y) : x = y := by
  have cmp : ∀ a b, Route uses a b → a = b ∨ r a < r b := by
    intro a b p
    induction p with
    | seed eq => exact .inl eq.symm
    | step edge _ ih =>
      right
      have lt := ord _ _ edge
      cases ih with
      | inl eq => exact eq.symm ▸ lt
      | inr earlier => exact Nat.lt_trans earlier lt
  have routes := (allSaturated f uses).mp ok
  rcases cmp x y (routes x y same) with h | h
  · exact h
  rcases cmp y x (routes y x same.symm) with k | k
  · exact k.symm
  · exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans h k))
/-!
# 10. A stopping certificate

A developer has a graph with cycles, a set of edits and a proposed list of affected declarations. She cannot provide a rank. She can, however, explain each item on her list and run one more pass over the edges. How should a reviewer use these two forms of evidence?

For a candidate p let one pass retain p and add every user of a member of p. Call p stable when every result of the pass already lies in p. The reverse inclusion is automatic because retention is part of the pass. Define a report to be justified when each listed item has a history. Stability certifies the absence of omissions only after checking the seeds. Justification certifies the absence of spurious additions.
-/

def Pass (u : D → D → Prop) (p : D → Prop) (x : D) :=
  p x ∨ ∃ y, u x y ∧ p y

def Stable (u : D → D → Prop) (p : D → Prop) :=
  ∀ x, Pass u p x → p x

/-!
**Theorem 10.1 · Review of an external report.** Let p contain the edits, be stable, and consist entirely of justified entries. Then membership in p is equivalent to being affected, point by point.

**Proof.** The justification gives the forward implication. To prove the other implication use least propagation. For an edge whose prerequisite is in p, introduce the prerequisite as the witness in the second alternative of Pass. Stability gives the desired membership. The base case uses the edit inclusion. The machine that prepared p plays no role in this check.
-/

theorem reviewReport (p : D → Prop) (contains : ∀ x, edit x → p x)
    (stable : Stable uses p) (valid : ∀ x, p x → Affected uses edit x)
    (x : D) : p x ↔ Affected uses edit x := by
  exact ⟨valid x, least p contains
    (fun i j edge h => stable i (.inr ⟨j, edge, h⟩)) x⟩

/-!
**Lemma 10.2 · Retention from the start.** Every edit is marked at every round.

**Proof.** Round zero tests the edit predicate. The left alternative of the next round keeps the previous evidence. Iterate that choice by induction on the round number. This elementary fact appeared locally inside the proof of the rank deadline. Here it becomes an interface for callers that do not possess a ranking.
-/

theorem kept (n : Nat) (x : D) (e : edit x) :
    marked uses edit n x := by
  induction n with
  | zero => exact e
  | succ _ ih => exact Or.inl ih

/-!
**Corollary 10.3 · The quiet round.** If the report at round n + 1 is contained in the report at round n, the latter already answers every query exactly.

**Proof.** Apply the review theorem to round n. Lemma 10.2 handles the seeds. The assumed inclusion is the stability test by the equation defining the next round. Soundness of round n was proved in Chapter 3. Notice that the inclusion must hold for every node simultaneously.
-/

theorem quietRound (u : D → D → Prop) (e : D → Prop) (n : Nat)
    (stop : ∀ x, marked u e (n+1) x → marked u e n x) (x : D) :
    marked u e n x ↔ Affected u e x := by
  exact reviewReport _ (kept n) stop (sound n) x

/-!
## Two erroneous shortcuts

One shortcut inspects a single client in two successive rounds. On the chain of Exercise 3.3 the client numbered two is absent in rounds zero and one, yet it appears later. A second shortcut accepts any solution of a recursive Boolean equation. In a cycle each spurious entry can point to the next as its explanation. To see the error, distinguish a finite derivation from the existence of a predecessor.

**Exercise 10.4 · A perfectly stable mistake.** With no edits, construct a nonempty report p satisfying the stronger equation that x belongs to p exactly when x is edited or reads some member of p. Prove that the actual report is empty.

**Solution.** Use the single vertex with a loop and list that vertex. In the forward direction of the equation choose the loop. In the other direction membership holds unconditionally. An actual history would have an edited origin by Theorem 6.2, which is impossible. A cycle gives a consistent set of local excuses even when no evidence starts the chain.
-/

theorem localExcuses :
    let u := fun _ _ : Unit => True
    let e := fun _ : Unit => False
    ∃ p : Unit → Prop, p () ∧
      (∀ x, p x ↔ e x ∨ ∃ y, u x y ∧ p y) ∧
      ∀ x, ¬ Affected u e x := by
  intro u e
  refine ⟨fun _ => True, trivial, ?_, ?_⟩
  · intro x
    exact ⟨fun _ => .inr ⟨x, trivial, trivial⟩, fun _ => trivial⟩
  · intro x h
    obtain ⟨_, impossible, _⟩ := (origin x).mp h
    exact impossible

/-!
# 11. Compiling a pass to a Boolean test

So far an edge has been a proposition. An arbitrary proposition need not come with an algorithm for finding its witnesses. For the executable version ask the author of the graph for the list of dependencies of each declaration. This is a finite branching assumption. There is still no requirement that the entire library admit a finite enumeration.

Let deps x be the list for x. Read a Boolean function paint as a predicate by asking for the equation paint x = true. We will first compile one pass, then iterate the compiled function. Splitting the proof this way gives a compact obligation to anyone optimizing the inner loop.
-/

def readsList (deps : D → List D) (x y : D) := y ∈ deps x

def scan (deps : D → List D) (paint : D → Bool) (x : D) :=
  paint x || (deps x).any paint

/-!
**Lemma 11.1 · A successful probe.** The Boolean scan at x returns true exactly when a pass over the list relation includes x, starting with the predicate that paint returns true.

**Proof.** Boolean disjunction returns true when at least one input does. The right input searches a list. The specification of list search says precisely that some member passes the test. Membership in the list is the chosen edge relation. Neither the position of the witness nor the number of times it occurs enters the proposition.

The two facts discharged by rewriting are standard library lemmas. Using only these two rewrites identifies the interface between the list implementation and our proof. An optimizer that changes the order of the list must preserve membership, though the number of probes before finding a witness may change.
-/

theorem scanLaw (deps : D → List D) (paint : D → Bool) (x : D) :
    scan deps paint x = true ↔
      Pass (readsList deps) (fun y => paint y = true) x := by
  unfold scan Pass readsList
  rw [Bool.or_eq_true, List.any_eq_true]

/-!
**Proposition 11.2 · Replacing the input table.** If for every y the test paint y = true is equivalent to p y, the scan implements one pass starting at p.

**Proof.** Use Lemma 11.1 to expose the two ways of succeeding. Translate an old mark by the assumed equivalence at x. For a witness keep the very same edge and translate the mark at its opposite end. Use the equivalences backwards to prove the converse. There is no need for an equality of functions with different result types.
-/

theorem scanSpec (deps : D → List D) (paint : D → Bool)
    (p : D → Prop) (ok : ∀ y, paint y = true ↔ p y) (x : D) :
    scan deps paint x = true ↔ Pass (readsList deps) p x := by
  rw [scanLaw]
  constructor
  · rintro (h | ⟨y, a, h⟩)
    · exact .inl ((ok x).mp h)
    · exact .inr ⟨y, a, (ok y).mp h⟩
  · rintro (h | ⟨y, a, h⟩)
    · exact .inl ((ok x).mpr h)
    · exact .inr ⟨y, a, (ok y).mpr h⟩

/-!
## Executing bounded search

The counter n is a bound on the depth searched from one client. This program builds the next predicate as a function calling the previous predicate. It can compute a shared prerequisite many times. A production implementation might store a table after each round. Proposition 11.2 isolates the relation the table must satisfy at every lookup.
-/

def runScan (deps : D → List D) (start : D → Bool) :
    Nat → D → Bool
  | 0 => start
  | n+1 => scan deps (runScan deps start n)

/-!
**Theorem 11.3 · Executable rounds.** At every depth and declaration the program returns true exactly for the corresponding mathematical mark, interpreting the initial Boolean table as the edit predicate.

**Proof.** At zero the two tests are identical. In the successor step, the inductive statement for all nodes provides the replacement equivalence of Proposition 11.2. A mathematical pass on the old marks is precisely the next round. The argument is uniform even at declarations with empty lists.
-/

theorem runSpec (deps : D → List D) (start : D → Bool)
    (n : Nat) (x : D) :
    runScan deps start n x = true ↔
      marked (readsList deps) (fun y => start y = true) n x := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact scanSpec deps _ _ ih x

/-!
Here is the dependency table for a small regression test.
-/

def littleDeps : Nat → List Nat
  | 1 => [0, 0]
  | 2 => [1]
  | _ => []

/-!
**Exercise 11.4 · A repeated import.** Edit zero. Give one two copies of the dependency zero and give two the list containing just one. Calculate the results at two for depths one and two, and use the specification to certify affectedness.

**Solution.** At depth one the program looks at the original status of one and finds false. At depth two the lookup at one reaches zero, which returns true on the first copy. The two Boolean calculations reduce by evaluation. Translate the second one to a mark by Theorem 11.3 and then to a history by soundness. Deleting the second copy would leave exactly the same successful witness.
-/

theorem duplicateRead :
    let b := fun x : Nat => x == 0
    runScan littleDeps b 1 2 = false ∧
    runScan littleDeps b 2 2 = true ∧
    Affected (readsList littleDeps) (fun y => b y = true) 2 := by
  intro b
  exact ⟨rfl, rfl, sound 2 2 ((runSpec littleDeps b 2 2).mp rfl)⟩
/-!
# 12. A deadline on a cyclic graph

The quiet round test is a stopping rule. Will a finite scheduler ever pass it? The graph may contain cycles. This time assume that a list of names covers the whole domain. Permit duplicates so that concatenating the inventories of several modules does not require a separate deduplication proof.

Count the entries of the list that pass the Boolean test for the current round. Since the scan retains old marks, the count cannot decrease. More importantly, a failed stop test forces an increase of at least one. The direction of this last implication is what gives us a bound on the number of rounds.
-/

/-!
**Lemma 12.1 · Counting retained entries.** If every success of p is a success of q, then the number of successes of p in any list is at most the number for q.

**Proof.** Induct on the list. Both counts start at zero. For a nonempty list apply the induction hypothesis to the tail. A successful head for p adds one to both sides by the assumption. A failing head adds zero on the left and either zero or one on the right. Equality of names is irrelevant, since the argument counts positions.
-/

theorem countRetained {p q : D → Bool}
    (keep : ∀ x, p x = true → q x = true) (xs : List D) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases h : p a = true
    · rw [ite_eq_left h, ite_eq_left (keep a h)]
      omega
    · rw [ite_eq_right h]
      omega

/-!
**Lemma 12.2 · Charging a new entry.** In the same situation, suppose that a member z of the list fails p and passes q. Then the count increases strictly.

**Proof.** Locate an occurrence by induction on the list. At the head, count retention on the tail and the extra success at the head give strict increase. If the occurrence is in the tail, its strict increase survives the head comparison of Lemma 12.1. There is no empty case with a member.
-/

theorem countNew {p q : D → Bool} (keep : ∀ x, p x = true → q x = true)
    (xs : List D) (z : D) (mem : z ∈ xs)
    (miss : p z ≠ true) (hit : q z = true) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp mem with eq | inside
    · subst a
      have weak := countRetained keep xs
      rw [ite_eq_right miss, ite_eq_left hit]
      omega
    · have lt := ih inside
      by_cases ha : p a = true
      · rw [ite_eq_left ha, ite_eq_left (keep a ha)]
        omega
      · rw [ite_eq_right ha]
        omega

/-!
## The discrete budget

We separate the numerical argument from the graph. Imagine being told only a sequence of counts and a ceiling m. If every transition through the one starting at m were a strict increase, the count at m + 1 would exceed the ceiling. The first count need not be known.

**Exercise 12.3 · Running out of room.** Prove that a sequence of naturals bounded above by m has some index n at most m where the next value is at most the current one. You may reason classically.

**Solution.** If there were no such n, all the first m + 1 transitions would be strict increases. Prove by induction that the value at k is at least k whenever k is at most m + 1. The initial estimate uses nonnegativity. At a successor combine the previous estimate and the strict increase. Substitute m + 1 to contradict the upper bound. The proof does not claim that an arbitrary bounded sequence eventually stops changing.
-/

theorem room (v : Nat → Nat) (m : Nat) (cap : ∀ i, v i ≤ m) :
    ∃ n, n ≤ m ∧ v (n+1) ≤ v n := by
  apply Classical.byContradiction
  intro no
  have growth : ∀ k, k ≤ m+1 → k ≤ v k := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro bound
      have prev := ih (by omega)
      have up : ¬ v (k+1) ≤ v k :=
        fun h => no ⟨k, by omega, h⟩
      omega
  have lower := growth (m+1) (by omega)
  have upper := cap (m+1)
  omega

/-!
**Theorem 12.4 · A finite deadline without a rank.** Suppose xs lists every declaration. Given any lists of dependencies and any initial Boolean table, some round at most the length of xs computes the exact affected predicate everywhere.

**Proof.** Count the successful positions after each round. The count is bounded by the length. Choose the index n supplied by the exercise. If any mark from round n + 1 were absent at n, the executable specification would give a new success. The disjunction in scan retains every old success. Charge the new entry using coverage and Lemma 12.2, contradicting the choice of n. The quiet round result now makes the marks exact, and the executable specification converts back to Booleans.

The proof uses a classical contradiction to exhibit an index in a proposition. An implementation can simply compare consecutive tables, including the comparison between the last allowed round and its successor. The bound allows this extra comparison.
-/

theorem finiteRound (deps : D → List D) (b : D → Bool)
    (xs : List D) (cover : ∀ x, x ∈ xs) :
    ∃ n, n ≤ xs.length ∧ ∀ x, runScan deps b n x = true ↔
      Affected (readsList deps) (fun y => b y = true) x := by
  obtain ⟨n, bound, flat⟩ :=
    room (fun i => xs.countP (runScan deps b i)) xs.length
      (fun _ => List.countP_le_length)
  have keep : ∀ x, runScan deps b n x = true →
      runScan deps b (n+1) x = true := by
    intro x h
    exact (runSpec deps b (n+1) x).mpr
      (.inl ((runSpec deps b n x).mp h))
  refine ⟨n, bound, fun x =>
    (runSpec deps b n x).trans (quietRound _ _ n ?_ x)⟩
  intro z hz
  apply (runSpec deps b n z).mp
  apply Classical.byContradiction
  intro miss
  have hit := (runSpec deps b (n+1) z).mpr hz
  exact Nat.not_lt_of_ge flat (countNew keep xs z (cover z) miss hit)

/-!
# 13. Why the first implementation is expensive

A proof of termination can conceal a disastrous running time. Take a chain in which each successor depends only on its predecessor. Suppose that no declaration is edited. Searching from depth n fails everywhere, so a straightforward evaluation of a disjunction has to inspect both alternatives. One asks about the same declaration at depth n less one. The other asks about its predecessor at that smaller depth.

We will count leaves in a fully expanded search tree. Choose a starting declaration at height at least n above the bottom of the chain. Every intermediate call then has a predecessor whenever it needs one. In contrast, a table indexed by height and depth computes each position at most once. These are models of work. Neither model counts allocations or predicts the number of seconds a particular system will take.
-/

def probes : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => probes n 0
  | n+1, h+1 => probes n (h+1) + probes n h

/-!
**Theorem 13.1 · Duplicate work.** At depth n and height at least n the expanded search makes exactly two to the power n initial probes.

**Proof.** At zero there is one probe. At a successor the height is positive, so both calls occur. Their heights are respectively unchanged and decreased by one. Each still bounds the previous depth, so both counts are two to the power of that depth by induction. Doubling gives the next power. The generalization over height is essential since the two recursive calls start at different places.
-/

theorem probeLaw (n h : Nat) (enough : n ≤ h) :
    probes n h = 2 ^ n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [probes, ih (h+1) (by omega), ih h (by omega),
        Nat.pow_succ, Nat.mul_two]

/-!
**Example 13.2 · A short chain.** At depth ten with starting height ten, compare the leaf count with the number of entries in a full rectangular table for heights and depths zero through ten.

**Proof.** Theorem 13.1 gives 1024. There are eleven choices of each coordinate, hence 121 positions. The rectangle even includes unreachable positions. Its cost per entry still has to include reading the list of prerequisites and storing the result. In particular the ratio of the two counts is not a measured speedup.
-/

theorem tenHigh : probes 10 10 = 1024 ∧ (10+1)*(10+1) = 121 := by
  exact ⟨probeLaw 10 10 (by decide), rfl⟩

/-!
## Trading time for storage

A table that keeps every round is useful for displaying an explanation. If the client needs only the last answer, two rows suffice. Represent a row as a function on the domain. To make the invariant explicit we allow an arbitrary implementation to choose the functions. The initial row must agree with the edits, and reading any next row must give the Boolean scan of the preceding row.

**Proposition 13.3 · Replacing the evaluator.** Under these two row laws, reading row n at any x agrees with runScan at depth n.

**Proof.** Induct on n. The initial equation supplies the base. For the successor, extensionality converts the pointwise hypothesis to equality of entire functions. Substitute this equality in the row law and use the defining equation of runScan. No part of the argument needs to inspect a row earlier than its predecessor.
-/

theorem rowLaw (deps : D → List D) (b : D → Bool)
    (table : Nat → D → Bool) (init : ∀ x, table 0 x = b x)
    (next : ∀ n x, table (n+1) x = scan deps (table n) x)
    (n : Nat) : ∀ x, table n x = runScan deps b n x := by
  induction n with
  | zero => exact init
  | succ n ih =>
    intro x
    rw [next, funext ih]
    rfl

/-!
**Exercise 13.4 · A tempting in-place update.** In littleDeps, initially mark only zero. Write the new value for one into the old table and then use this modified table to compute two. Compare with the synchronous first row at two. What part of the row argument breaks?

**Solution.** The scan for one reads zero and returns true. Writing that bit leaves both zero and one marked. The scan for two now succeeds because it sees one. In the synchronous first row it still sees the unmarked one and fails. Thus the second lookup violates the next-row equation at two. This example concerns the meaning of a round. A proof of eventual convergence for a different update discipline would need its own invariant.
-/

theorem earlyWrite :
    let b := fun x : Nat => x == 0
    let patched := fun x => if x = 1 then scan littleDeps b 1 else b x
    scan littleDeps patched 2 = true ∧
      scan littleDeps b 2 = false := by
  exact ⟨rfl, rfl⟩
/-!
# 14. Certificates of absence

A positive history explains why a file was rebuilt. What can we display when an auditor questions an omission? Asking the auditor to trust that a search returned nothing misses the opportunity to supply a short proof. Give the auditor a region containing the query, closed toward prerequisites and free of edits. Each check now concerns one vertex or one edge.

One possible region is the full collection of clean nodes. A much smaller one might consist of the declarations involved in constructing a single exported map. A reviewer can accept either choice using the same rule.
-/

structure Shield (u : D → D → Prop) (e p : D → Prop) : Prop where
  quiet : ∀ x, p x → ¬ e x
  closed : ∀ x y, p x → u x y → p y

/-!
**Theorem 14.1 · Checking a shield.** Every member of a shield is clean.

**Proof.** Apply least propagation to the predicate of lying outside the shield. At a seed, shield membership contradicts quietness. If a prerequisite is outside and its user is inside, closure puts the prerequisite inside as well. This contradiction places the user outside. Thus an affected query could never be a member.
-/

theorem shieldSound {p : D → Prop} (s : Shield uses edit p)
    (x : D) (hx : p x) : ¬ Affected uses edit x := by
  intro h
  exact least (fun a => ¬ p a) (fun a e ha => s.quiet a ha e)
    (fun a b edge out ha => out (s.closed a b ha edge)) x h hx

/-!
**Proposition 14.2 · Completeness.** A node is clean exactly when some shield contains it.

**Proof.** For a clean node use the predicate of being clean. Both fields of the record are the conclusions of Exercise 1.2. Conversely use Theorem 14.1. The construction is logical. A certificate format that insists on a finite list might be too narrow for a node with infinitely many prerequisites.
-/

theorem hasShield (x : D) :
    (¬ Affected uses edit x) ↔ ∃ p, Shield uses edit p ∧ p x := by
  constructor
  · intro h
    refine ⟨fun y => ¬ Affected uses edit y, ⟨?_, ?_⟩, h⟩
    · exact fun y k => (boundary y k).1
    · exact fun y z k => (boundary y k).2 z
  · rintro ⟨p, s, hx⟩
    exact shieldSound s x hx

/-!
## A canonical choice

If someone sends an enormous shield, start at the query and follow only the requirements forced by closure. Every visit to a new prerequisite enlarges the demanded region from Chapter 7. The following two results prove that this procedure has identified the right specification for shrinking a certificate.

**Lemma 14.3 · The unavoidable part.** Every shield containing t contains each x with a route from x to t.

**Proof.** Hold x fixed. Prove by induction on a route that membership of its endpoint forces membership of x. At the seed use equality of the starting node with x. At an extension, closure moves membership back to the previous endpoint. Feed that proof to the induction hypothesis. This reverses the direction of an entire route by contravariance of implication.
-/

theorem unavoidable {p : D → Prop} (s : Shield uses edit p)
    (x t : D) (route : Route uses x t) : p t → p x := by
  induction route with
  | seed eq => exact fun h => eq ▸ h
  | step edge _ ih => exact fun h => ih (s.closed _ _ h edge)

/-!
**Exercise 14.4 · The smallest shield.** For a clean t prove that the predicate of having a route to t is a shield containing t. Explain the minimality statement that follows.

**Solution.** An edit at any member could be spliced with the member's route, contradicting cleanliness. Prepending one edge gives closure by the chaining lemma. The empty route places t inside. Lemma 14.3 shows inclusion of this particular shield into every possible competitor containing t. The comparison is inclusion of sets, which permits a compact symbolic description of a very large region.
-/

theorem minimumShield (t : D) (ok : ¬ Affected uses edit t) :
    Shield uses edit (fun x => Route uses x t) ∧ Route uses t t := by
  refine ⟨⟨?_, ?_⟩, .seed rfl⟩
  · exact fun _ p e => ok (splice (.seed e) p)
  · exact fun _ _ p edge => chainRoute (.step edge (.seed rfl)) p

/-!
# 15. Ranking only the proof under review

A large project sometimes contains an unused component with a circular specification. A reviewer of a different component may be able to justify all of its dependencies without resolving that cycle. Requiring a single strict rank on the entire project would make this local review impossible.

Here is another form of evidence. A declaration is accessible when all its prerequisites are accessible, with this rule read inductively. Lean supplies the predicate Acc. Its relation takes the smaller element first, so we reverse the arguments of uses. A proof of accessibility can branch over arbitrarily many prerequisites without giving a uniform natural bound on their ranks.
-/

def Ready (u : D → D → Prop) (x : D) :=
  Acc (fun y z => u z y) x

/-!
**Lemma 15.1 · Rank supplies accessibility.** If a strict ranking exists, then every declaration is accessible.

**Proof.** Induct strongly on the rank of a declaration. To construct accessibility it suffices to construct it for each prerequisite. Apply the induction hypothesis at that prerequisite using the strict inequality. Generalize the declaration so the induction can move to any prerequisite having the required smaller rank.
-/

theorem rankReady (r : D → Nat) (ord : Ranked uses r) (x : D) :
    Ready uses x := by
  generalize eq : r x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    apply Acc.intro
    intro y edge
    have lt := ord x y edge
    rw [eq] at lt
    exact ih (r y) lt y rfl

/-!
**Theorem 15.2 · Local review.** Given a local agreement contract, the old and fresh assignments agree at a clean accessible declaration.

**Proof.** Induct on accessibility with the cleanliness assumption still to be supplied. At a declaration x the induction hypothesis accepts any prerequisite and its edge, then asks for cleanliness there. The clean boundary theorem supplies that evidence as well as the absence of a direct edit at x. Apply the local contract to conclude. This proof uses only the part of the graph exposed by one accessibility witness.
-/

theorem localReview (old fresh : D → V)
    (contract : Local uses edit old fresh) (x : D)
    (ready : Ready uses x) : ¬ Affected uses edit x →
      old x = fresh x := by
  induction ready with
  | intro a _ ih =>
    intro clean
    obtain ⟨unchanged, below⟩ := boundary a clean
    exact contract a unchanged (fun y h => ih y h (below y h))

/-!
## Infinitely many finite obligations

A schema asks for a proof for every size n. The proof for n + 1 uses the proof for n. A final declaration collects all these proofs. Numbered declarations admit their usual natural rank, but what natural number could be placed above all of them? Use an optional natural number as the name. The missing number denotes the collector.
-/

def fan : Option Nat → Option Nat → Prop
  | none, some _ => True
  | some (n+1), some m => m = n
  | _, _ => False

/-!
**Example 15.3 · A ready collector.** Every vertex of the fan is accessible.

**Proof.** First prove accessibility of every numbered vertex by ordinary induction. Zero has no prerequisites. For a successor the sole possible prerequisite is the previous number, available by induction. For the collector, the only possible prerequisites are numbered vertices, all covered by the first argument.
-/

theorem fanReady (a : Option Nat) : Ready fan a := by
  have numbered : ∀ n, Ready fan (some n) := by
    intro n
    induction n with
    | zero =>
      apply Acc.intro
      rintro (_ | m) h <;> cases h
    | succ n ih =>
      apply Acc.intro
      rintro (_ | m) h
      · cases h
      · change m = n at h
        exact h.symm ▸ ih
  cases a with
  | some n => exact numbered n
  | none =>
    apply Acc.intro
    rintro (_ | n) h
    · cases h
    · exact numbered n

/-!
**Exercise 15.4 · No natural rank.** Prove that the graph of Example 15.3 admits no strict natural ranking.

**Solution.** Induct on n to see that the rank of the vertex labeled n is at least n. The base uses nonnegativity and the step uses the edge to its predecessor. Now take n to be the proposed rank of the collector itself. Its edge to n requires a number at least n to be strictly smaller than n. This is impossible. An infinite family is essential to this particular example.
-/

theorem fanUnranked : ¬ ∃ r, Ranked fan r := by
  rintro ⟨r, h⟩
  have lower : ∀ n, n ≤ r (some n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have lt := h (some (n+1)) (some n) rfl
      omega
  exact Nat.not_lt_of_ge (lower (r none))
    (h none (some (r none)) trivial)
/-!
# 16. What a client can observe

A definition may be replaced by a record containing extra certificates, caches and names for intermediate results. Comparing whole records would reject practically every such change. What if a client reads only a small interface? We need a contract that speaks about the observations made at each particular declaration.

Let same x be a proposition chosen by the reviewer. For example, two implementations of a quotient map may be required to agree on all classes of cycles after transport along a specified identification of quotients. The implementation types need not coincide. A local rule must show preservation of exactly this comparison, assuming the comparisons selected for the prerequisites. A developer who promises equality of outputs but reads an internal diagnostic field may be unable to justify the rule.
-/

def Preserved (u : D → D → Prop) (e same : D → Prop) :=
  ∀ x, ¬ e x → (∀ y, u x y → same y) → same x

/-!
**Theorem 16.1 · Reuse of observations.** Given the preservation rule for a comparison, the comparison holds at every clean accessible declaration.

**Proof.** Induct on accessibility, keeping cleanliness as a premise. At the current declaration use the absence of a direct edit. For each prerequisite restrict cleanliness along its edge and apply its induction hypothesis. Feed the resulting comparisons into the preservation rule. No operation on equalities was required in this proof. This explains how the earlier argument extends to relations between representations.
-/

theorem compareClean {same : D → Prop} (law : Preserved uses edit same)
    (x : D) (ready : Ready uses x) :
    ¬ Affected uses edit x → same x := by
  induction ready with
  | intro a _ ih =>
    intro ok
    exact law a (boundary a ok).1
      (fun y h => ih y h ((boundary a ok).2 y h))

/-!
**Lemma 16.2 · Pairing comparisons.** If two comparisons each obey a preservation rule on the same inputs, their conjunction does too.

**Proof.** Given paired comparisons at the prerequisites, project the first component everywhere to use the first rule. Project the second everywhere to use the second rule. The absence of a local edit is shared. Pair the conclusions. This supplies a simple way to combine a mathematical review with a check of a separate interface condition.
-/

theorem compareBoth {a b : D → Prop} (p : Preserved uses edit a)
    (q : Preserved uses edit b) :
    Preserved uses edit (fun x => a x ∧ b x) := by
  intro x ok all
  exact ⟨p x ok (fun y h => (all y h).1),
    q x ok (fun y h => (all y h).2)⟩

/-!
## Changing the promise

A frequent mistake is to weaken the exported comparison after proving a preservation lemma. The resulting conclusion is easier to establish, but so are the premises provided to clients. A proof of the old rule may have depended on their full strength. First see which change of comparisons is always valid.

**Proposition 16.3 · A change of language.** If two comparisons are equivalent at every vertex, preservation of the first gives preservation of the second.

**Proof.** Convert all prerequisite evidence from the new comparison back to the old one. Apply the old rule. Convert the conclusion forward at the user. Thus each direction of the equivalence has a distinct use.
-/

theorem compareIff {a b : D → Prop} (p : Preserved uses edit a)
    (change : ∀ x, a x ↔ b x) : Preserved uses edit b := by
  intro x ok all
  exact (change x).mp (p x ok (fun y h => (change y).mpr (all y h)))

/-!
**Exercise 16.4 · Weakening the prerequisite.** On two vertices with one edge find comparisons a and b such that a implies b everywhere, preservation holds for a and fails for b. Arrange for the prerequisite to be edited.

**Solution.** Let true use false and let the latter be edited. Set a to be false everywhere. At false the unedited premise is impossible. At true the prerequisite comparison is impossible. Thus the rule holds. Permit b at false alone. Its prerequisite premise is now satisfied at true but its conclusion fails there. This example exposes a failure of local compositionality even though a pointwise implication is available.
-/

theorem weakerFails :
    let u := fun x y : Bool => x = true ∧ y = false
    let e := fun x : Bool => x = false
    let a := fun _ : Bool => False
    let b := fun x : Bool => x = false
    (∀ x, a x → b x) ∧ Preserved u e a ∧ ¬ Preserved u e b := by
  intro u e a b
  refine ⟨fun _ h => False.elim h, ?_, ?_⟩
  · intro x ok all
    cases x with
    | false => exact ok rfl
    | true => exact all false ⟨rfl, rfl⟩
  · intro law
    exact (Ne.symm Bool.false_ne_true)
      (law true (Ne.symm Bool.false_ne_true) (fun _ h => h.2))

/-!
# 17. Stopping at a verified interface

After checking an edited module, the reviewer proves that its exported behavior agrees with the previous version. Continuing to invalidate every dependent declaration could be wasteful. How can one cut propagation at a collection of verified interfaces without treating those interfaces as unedited?

**Figure 17 · Two routes to the target.** An edit goes from zero to three along either branch. A checked comparison at one interrupts only the upper branch.

Write stop x when an independent comparison has been supplied at x. Delete all incoming propagation into a stop, including a direct edit there. A client of a stop still has a real dependency. Its preservation rule will need the independently supplied comparison. We retain these edges even though the stop itself can no longer transmit a mark.
-/

def Through (u : D → D → Prop) (stop : D → Prop) (x y : D) :=
  u x y ∧ ¬ stop x

def Live (u : D → D → Prop) (e stop : D → Prop) :=
  Affected (Through u stop) (fun x => e x ∧ ¬ stop x)

/-!
**Lemma 17.1 · Two bounds on a live mark.** A live mark is an ordinary affected declaration and lies outside the stopping set.

**Proof.** Induct on the live history. An initial mark includes both a genuine edit and exclusion from the stops. An extension contains a genuine edge and exclusion of its user from the stops. Extend the ordinary history supplied by induction and keep this latest exclusion.
-/

theorem liveBound {s : D → Prop} (x : D) (h : Live uses edit s x) :
    Affected uses edit x ∧ ¬ s x := by
  induction h with
  | seed change => exact ⟨.seed change.1, change.2⟩
  | step edge _ ih => exact ⟨.step edge.1 ih.1, edge.2⟩

/-!
**Theorem 17.2 · A justified cut.** Suppose membership in the stopping set is decidable. Assume a preservation rule and a proof of the comparison at every stop. At every accessible declaration without a live mark the comparison holds.

**Proof.** Apply Theorem 16.1 to the pruned graph. First transport accessibility by induction, forgetting the extra condition on each pruned edge. For the new preservation rule decide whether the current declaration is a stop. If so return its independent comparison immediately. Otherwise an actual edit would be a live seed, contradicting the absence of such a seed in the premise. Every actual prerequisite edge now qualifies as a pruned edge, so use the original rule with the evidence supplied for these prerequisites.

The proof has two distinct clients of the stopping condition. It provides a direct certificate in one branch and recovers all the original inputs in the other. A tool that simply suppresses work on a list of trusted names must still explain where the first branch obtains its evidence.
-/

theorem verifiedCut {s same : D → Prop} [DecidablePred s]
    (p : Preserved uses edit same) (checked : ∀ x, s x → same x)
    (x : D) (r : Ready uses x) (ok : ¬ Live uses edit s x) :
    same x := by
  have sub : Ready (Through uses s) x := by
    clear ok
    induction r with
    | intro a _ ih =>
      exact Acc.intro a (fun y edge => ih y edge.1)
  refine compareClean ?_ x sub ok
  intro a clean below
  by_cases h : s a
  · exact checked a h
  · exact p a (fun e => clean ⟨e, h⟩)
      (fun y edge => below y ⟨edge, h⟩)

/-!
## Monotonicity and bypasses

A new verified interface can reduce the work requested by the conservative policy. A proof of a cut at one module offers no protection on a different route to the same target.

**Proposition 17.3 · Adding stops.** If every stop in s is also in t, every live mark under t remains live under s.

**Proof.** Replay the history. At a seed, exclusion from t forces exclusion from s by the inclusion. The same conversion works at the user endpoint of each edge. All actual edges and edits are unchanged.
-/

theorem moreStops {s t : D → Prop} (inc : ∀ x, s x → t x)
    (x : D) (h : Live uses edit t x) : Live uses edit s x := by
  induction h with
  | seed e => exact .seed ⟨e.1, fun k => e.2 (inc _ k)⟩
  | step edge _ ih =>
    exact .step ⟨edge.1, fun k => edge.2 (inc _ k)⟩ ih

/-!
**Exercise 17.4 · The bypass.** Use declarations numbered zero to three. Edit zero. Let one and two read zero and let three read both branches. Verify one. Exhibit a live history to three. Then verify both branches and prove that three ceases to be live.

**Solution.** The history through two visits neither one nor any other stop in the first experiment. For the second, use a shield in the pruned graph consisting of one, two and three. None is a seed. The only allowed user among those three with any remaining edges is three, and both its prerequisites are inside. Apply shield soundness. The arithmetic encoding below allows additional natural numbers as isolated vertices.
-/

theorem bypass :
    let u := fun x y : Nat =>
      ((x = 1 ∨ x = 2) ∧ y = 0) ∨ (x = 3 ∧ (y = 1 ∨ y = 2))
    let e := fun x : Nat => x = 0
    Live u e (fun x => x = 1) 3 ∧
      ¬ Live u e (fun x => x = 1 ∨ x = 2) 3 := by
  intro u e
  constructor
  · exact .step (y := 2) ⟨.inr ⟨rfl, .inr rfl⟩, by decide⟩
      (.step (y := 0) ⟨.inl ⟨.inr rfl, rfl⟩, by decide⟩
        (.seed ⟨rfl, by decide⟩))
  · apply shieldSound (p := fun x : Nat => 1 ≤ x ∧ x ≤ 3)
      _ 3 (by decide)
    constructor
    · intro x hx h
      have eq : x = 0 := h.1
      omega
    · intro x y _ edge
      unfold Through at edge
      dsimp [u] at edge
      omega
/-!
# 18. Reading the project's own proof terms

We have enough mathematics to conduct an experiment on this book. Select the following five declarations by name. The first two are least and boundary, followed by reuse, simulate and conservative. Ask which of these names occur directly in the types and proof terms of the five declarations after elaboration. Restrict both ends of every edge to the selection. This last restriction matters. Even an induction principle generated by Lean is outside this tiny study.

**Figure 18 · A proof with two inputs.** The two chains of direct proof references share their last user. Here the arrows run from a result to its client.

Here is the observed table, in user-to-prerequisite order. Among the selected names neither least nor boundary has an input. The proof of reuse mentions boundary. The proof of simulate mentions least. The proof of conservative mentions both reuse and simulate. The selected types have no such references. In particular searching only the types would miss the entire experiment.

A direct way to check the table by hand is to read the five proofs. In conservative, applying reuse opens a goal about cleanliness on the small graph. The final application of simulate discharges it by contradiction. This is the point where the two chains join. The four edges below are the input data for our next calculations.
-/

inductive Sample where
  | least | boundary | reuse | simulate | conservative
  deriving DecidableEq

def inputs : Sample → List Sample
  | .least | .boundary => []
  | .reuse => [.boundary]
  | .simulate => [.least]
  | .conservative => [.reuse, .simulate]

def height : Sample → Nat
  | .least | .boundary => 0
  | .reuse | .simulate => 1
  | .conservative => 2

/-!
**Lemma 18.1 · A small schedule.** The displayed heights rank the observed table.

**Proof.** Inspect the two possible users of height one. Each list contains one node of height zero. The user of height two has two entries of height one. The two remaining lists are empty. Case analysis on both endpoints discharges the same finite collection of checks in Lean.
-/

theorem inputRank : Ranked (readsList inputs) height := by
  intro x y
  unfold readsList
  cases x <;> cases y <;> decide

/-!
**Example 18.2 · A delayed failure.** If least alone is edited, conservative is missed at depth one but is affected in the sample.

**Proof.** The two immediate dependencies of conservative are initially clean of direct edits. At depth two the scan through simulate succeeds. Convert the resulting Boolean success to a mark and hence to a history. This computation certifies a statement about the displayed table. Whether the change is a genuine breaking change for a client is a separate review.
-/

theorem sampleHit :
    let b := fun x : Sample => decide (x = .least)
    runScan inputs b 1 .conservative = false ∧
      Affected (readsList inputs) (fun x => b x = true)
        .conservative := by
  intro b
  exact ⟨rfl, sound 2 _ ((runSpec inputs b 2 .conservative).mp rfl)⟩

/-!
**Exercise 18.3 · A negative query.** For the same edit, certify that reuse is clean, using the rank deadline and one executable lookup.

**Solution.** Its rank is one. Any history would therefore be detected by round one. By the executable specification the Boolean scan would return true. Yet the lookup inspects just reuse and boundary, neither of which is the edit, and reduces to false. The proof uses an impossible Boolean equality to close the goal.
-/

theorem sampleMiss :
    let b := fun x : Sample => decide (x = .least)
    ¬ Affected (readsList inputs) (fun x => b x = true) .reuse := by
  intro b h
  have m := (deadline height inputRank 1 .reuse (by decide)).mpr h
  have yes := (runSpec inputs b 1 .reuse).mpr m
  exact Bool.false_ne_true yes

/-!
## Repeating the measurement

The companion program trace.py takes the list of numbered theorem names from the proof audit. It first compares the stored digest with the source file. It then asks Lean to elaborate a copy with the command elaboration library imported, followed by a command that looks up each constant in the environment. For a theorem it examines the type and the stored proof body separately. On each expression it collects the constant names and emits a row for each referenced constant also in the chosen list. The program fails if a theorem or its body cannot be read.

To reproduce the experiment, run python trace.py in the directory containing the book and its audit file, with the specified Lean executable on the search path. The three tab-separated columns give the user, the position and the prerequisite. Retain only rows whose first and third entries both belong to the five names above, each prefixed with F24 and a dot. Compare the resulting rows with inputs. An absent user has an empty list. Reversing the two name columns answers a different question.

Two kinds of information disappear. First, if a proof calls an auxiliary definition which calls a selected theorem, the direct edge to the auxiliary definition disappears under restriction. It does not become a shortcut. Second, an unsuccessful attempt by a tactic can influence search without leaving a constant in the final term. The extra import for inspection could itself affect elaboration. Accordingly the observations describe a specific instrumented run. They are useful for finding review targets, and cannot justify an unconditional cache hit.

## A small refactoring experiment

Substitute the body of the simulation argument into conservative, specializing least directly to the larger report. The dependency on simulate should disappear if the new body never invokes it. Keep the signature fixed. A name-based report on the new term can differ from the old one even though the proposition proved is exactly the same. Here is the replacement checked in the same development.

**Proposition 18.4 · A second route to safe overestimation.** Under the assumptions of Corollary 4.2, the old and fresh values agree at the selected node.

**Proof.** Suppose the node had a small history. Induct using the larger affected predicate as the candidate closed collection. Retain every edit and turn each small edge into a large edge by coverage. The resulting large history contradicts reported cleanliness. Reuse now applies on the actual graph. This proof makes the dependence on least explicit in the last subgoal.
-/

theorem inlined (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (r : D → Nat)
    (hr : Ranked small r) (old fresh : D → V)
    (ok : Local small edit old fresh) (x : D)
    (clean : ¬ Affected big edit x) : old x = fresh x := by
  apply reuse old fresh r hr ok x
  intro h
  apply clean
  exact least (Affected big edit) (fun _ e => .seed e)
    (fun a b edge prev => .step (covers a b edge) prev) x h

/-!
Look up the rows for inlined in the companion table. A direct dependence on least has replaced one on simulate. Keeping the separate lemma lets future readers see a reusable monotonicity principle. Inlining can shorten the apparent distance to a foundational result while making the proof harder to repair in several places. The next part asks how to design a mathematical interface worth keeping.
-/

/-!
# 19. A boundary for a library

Consider a library that calculates which facts follow from a collection of hypotheses. The first contributor represents a derivation by a tree. A second wants to use intersection over all theories satisfying the hypotheses. The author of a geometry chapter wants to use either implementation to reason about spans. Which changes should force a revision of the geometry proofs?

Here is a design experiment for the next sixteen chapters. We shall grow a small library in public, giving each client the weakest interface we can justify. We begin with inclusion of collections, introduce closure through its laws, construct it in two ways and end with a migration involving three representations. Along the way keep a list of the places where we inspect an implementation. Those places locate the most expensive parts of a future edit.

## Observations before equality

A collection on X is a predicate on X. The observation at x is the proposition that x belongs. It makes sense to replace S by T in a positive occurrence if every member of S belongs to T. For replacement in either direction we can ask for two such inclusions. We use an abbreviation for the carrier so that application of a collection to a point reduces to ordinary function application. Our first public relation takes the point as an explicit argument. This lets us ask for the proof at a particular point even before a membership proof is available.
-/

section

variable {X Y Z : Type}

abbrev apiSet (X : Type) := X → Prop

def apiIncl (S T : apiSet X) := ∀ x, S x → T x

/-!
**Lemma 19.1 · Passing a certificate.** If S is included in T and T in U, then S is included in U.

**Proof.** Keep the observed point fixed. Feed its certificate for S to the first inclusion, then feed the resulting certificate for T to the second. The point is shared by the two applications even if some other point also happens to lie in all three sets.
-/

theorem apiThrough {S T U : apiSet X}
    (h : apiIncl S T) (k : apiIncl T U) : apiIncl S U := by
  exact fun x hx => k x (h x hx)

/-!
**Proposition 19.2 · A single gate for equality.** Two predicates are equal if each is included in the other.

**Proof.** At each point the two inclusions give the forward and reverse maps of an equivalence of propositions. Propositional extensionality turns this into equality of the two propositions. Function extensionality assembles the pointwise equalities into equality of predicates.
-/

theorem apiExt {S T : apiSet X}
    (h : apiIncl S T) (k : apiIncl T S) : S = T := by
  funext x
  exact propext ⟨h x, k x⟩

/-!
The distinction has practical force. A maintainer who audits dependence on extensionality can follow the callers of apiExt. Clients proving only one inclusion can proceed with ordinary implication. For example, a checker that certifies an upper bound on the set of consequences needs just one direction. Issuing the same bound as an equality promises much more.

## A test client

Suppose two independent pieces of software export lists of consequences and we are interested in consequences certified by both. At the predicate interface their joint answer is intersection. The next result states how to test that answer without examining the representation of any individual certificate.
-/

def apiMeet (S T : apiSet X) : apiSet X := fun x => S x ∧ T x

/-!
**Theorem 19.3 · Testing an intersection.** A collection U is included in the intersection of S and T precisely when it is included in S and included in T.

**Proof.** Given the first inclusion, observe it at any member of U. Projecting the first field yields membership in S, and projecting the second yields membership in T. Conversely, use both supplied inclusions on the same input and pair the two answers.
-/

theorem apiTestMeet (U S T : apiSet X) :
    apiIncl U (apiMeet S T) ↔ apiIncl U S ∧ apiIncl U T := by
  constructor
  · intro h
    exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
  · exact fun h x hx => ⟨h.1 x hx, h.2 x hx⟩

/-!
**Exercise 19.4 · A client with no projections on members.** Derive commutativity of intersection using its test alone together with the interface for inclusion. In particular, avoid opening up membership in either intersection. Hint. What does the test say about the inclusion of a collection in itself?

**Solution.** To compare the two intersections in one direction, test the first against itself by the identity inclusion. This yields its inclusions into S and T. Supply those inclusions in reverse order to the test for the second intersection. The argument works for arbitrary inputs, so apply it again with the inputs swapped, then use the equality gate.
-/

theorem apiSwapMeet (S T : apiSet X) :
    apiMeet S T = apiMeet T S := by
  have swap (A B : apiSet X) :
      apiIncl (apiMeet A B) (apiMeet B A) := by
    obtain ⟨a, b⟩ := (apiTestMeet (apiMeet A B) A B).mp
      (fun _ h => h)
    exact (apiTestMeet _ _ _).mpr ⟨b, a⟩
  exact apiExt (swap S T) (swap T S)

/-!
# 20. Packaging a closure operator

In a geometry library the span of vectors contains the generators, grows when more vectors are offered and gains nothing when generated twice. In a logic library the consequence operation obeys precisely these rules for deductively closed theories. Both teams may need the same lemma about replacing a set of generators by consequences. An early decision concerns where to put the three hypotheses.

Passing them one by one makes individual dependencies visible. Once an operation has several users, each user must also transport proofs of the laws when changing carriers. A bundle makes it possible to pass one checked object and recover its laws by projection. We store one direction of idempotence. The missing inclusion follows by applying extensivity to the already generated set.

## The record

The field run gives the operation. We say that a set is fixed when applying run returns a subset of the original set. We can consume this condition as a function on membership proofs. In the listings, C.run S x asks whether x belongs to the closure of S under C.
-/

structure apiClosure (X : Type) where
  run : apiSet X → apiSet X
  unit : ∀ S, apiIncl S (run S)
  mono : ∀ {S T}, apiIncl S T → apiIncl (run S) (run T)
  join : ∀ S, apiIncl (run (run S)) (run S)

def apiFixed (C : apiClosure X) (S : apiSet X) :=
  apiIncl (C.run S) S

/-!
**Lemma 20.1 · Equality on fixed inputs.** A set S is fixed by C if and only if its closure equals S.

**Proof.** The fixed condition supplies one inclusion and the unit field supplies the reverse. Apply extensionality. Conversely, replace the closure by S using the equation in the inclusion to be proved. Identity supplies the result.
-/

theorem apiFixedEq (C : apiClosure X) (S : apiSet X) :
    apiFixed C S ↔ C.run S = S := by
  constructor
  · exact fun h => apiExt h (C.unit S)
  · intro h
    unfold apiFixed
    rw [h]
    exact fun _ p => p

/-!
**Theorem 20.2 · The least fixed extension.** For a fixed target T, the closure of S lies in T exactly when S lies in T.

**Proof.** To go from the closure to the generators, precede the supplied inclusion by extensivity. In the other direction apply monotonicity to obtain an inclusion into the closure of T. The fixed condition for T takes this last set back into T.
-/

theorem apiLeast (C : apiClosure X) (S T : apiSet X)
    (closed : apiFixed C T) :
    apiIncl (C.run S) T ↔ apiIncl S T := by
  exact ⟨fun h => apiThrough (C.unit S) h,
    fun h => apiThrough (C.mono h) closed⟩

/-!
One can read this equivalence as a recipe for finding the next step in a proof. Given an inclusion with a generated source, look first at the target. If the target is closed, the entire induction on derivations may already have been done. A proof using apiLeast will survive a change from derivations to any new implementation satisfying the record.

**Corollary 20.3 · Substitution of derived facts.** If every fact of S follows from T, then every consequence of S follows from T.

**Proof.** The closure of T is fixed by the join law. Use it as the target of the least extension theorem. Its right hand condition is exactly the hypothesis on the facts of S.
-/

theorem apiSubstitute (C : apiClosure X) {S T : apiSet X}
    (h : apiIncl S (C.run T)) : apiIncl (C.run S) (C.run T) := by
  exact (apiLeast C S (C.run T) (C.join T)).mpr h

/-!
## The price of dropping a hypothesis

**Exercise 20.4 · The indiscriminate closure.** Construct an operation on collections of natural numbers satisfying all three laws and an input S contained in a target T for which the closure of S escapes T. What feature of the target makes the preceding reduction unavailable?

**Solution.** Let every input produce every number. All three laws have trivial conclusions at each tested point. Take both S and T empty. Their inclusion is immediate. Zero lies in the closure of S and its membership in T would be a contradiction. The same point witnesses that T fails the fixed condition.
-/

theorem apiUniversalEscape :
    ∃ (C : apiClosure Nat) (S T : apiSet Nat),
      apiIncl S T ∧ ¬ apiIncl (C.run S) T ∧ ¬ apiFixed C T := by
  let allFacts : apiClosure Nat :=
    { run := fun _ _ => True
      unit := fun _ _ _ => trivial
      mono := fun _ _ _ => trivial
      join := fun _ _ _ => trivial }
  refine ⟨allFacts, fun _ => False, fun _ => False, ?_, ?_, ?_⟩
  · exact fun _ h => h
  · exact fun h => h 0 trivial
  · exact fun h => h 0 trivial

/-!
The decision to store only the collapsing inclusion in the join field paid off here. Constructing the example required no equality proof. In a library with several constructors for closures, any field equivalent to a more convenient membership rule deserves the same scrutiny. The public equality can be derived once for clients who use rewriting.
-/

/-!
# 21. Generating by tests

One team has a large collection of validators. Each validator describes a region of acceptable values, and it is known how to prove that the region contains some seed data. The team would like to derive further values that pass every such validator. No common algorithm for the validators is available. Can they export an instance of the closure interface?

Let P be a predicate on collections. Think of the collections satisfying P as tests. A point passes the tests for S if every test containing S contains that point. This definition uses a conditional inside a universal quantifier. Existence of a test is optional. In the absence of tests the condition holds for every point, as one would expect from intersection of an empty family.
-/

def apiPass (P : apiSet X → Prop) (S : apiSet X) : apiSet X :=
  fun x => ∀ T, P T → apiIncl S T → T x

/-!
**Lemma 21.1 · Seeds pass.** The collection of points passing the tests for S includes every member of S.

**Proof.** Take any seed and any qualifying test. Apply the inclusion of the seeds into the test to the chosen seed. The proof that the test qualifies under P goes unused, since its inclusion alone suffices at this step.
-/

theorem apiPassUnit (P : apiSet X → Prop) (S : apiSet X) :
    apiIncl S (apiPass P S) := by
  exact fun x hx _ _ h => h x hx

/-!
**Lemma 21.2 · Fewer checks.** If S lies in U, then every point passing the tests for S passes the tests for U.

**Proof.** A test containing U contains S by transitivity. Give it to the original certificate. Enlarging the input makes the family of tests smaller, which makes the intersection larger. The two changes of direction explain the final monotonicity.
-/

theorem apiPassMono (P : apiSet X → Prop) {S U : apiSet X}
    (h : apiIncl S U) : apiIncl (apiPass P S) (apiPass P U) := by
  exact fun _ hx T pt u => hx T pt (apiThrough h u)

/-!
**Proposition 21.3 · Testing twice.** A point passing the tests for the set of all passing points also passes the original tests.

**Proof.** Fix an original test T. A passing point belongs to T by the defining universal property, so T contains the full set of passing points. Thus T is an eligible test in the second round. Apply the second round certificate to this same T.
-/

theorem apiPassJoin (P : apiSet X → Prop) (S : apiSet X) :
    apiIncl (apiPass P (apiPass P S)) (apiPass P S) := by
  intro _ hx T pt st
  exact hx T pt (fun _ hy => hy T pt st)

/-!
## Freezing the construction

The three lemmas have exactly the signatures required by the bundle. We make a transparent definition. A client now has a choice. Applying the run projection reduces to apiPass, allowing the client to supply a specific test. Applying the inherited least extension theorem avoids even mentioning the tests. We will use both routes, with an explicit boundary between them.
-/

def apiByTests (P : apiSet X → Prop) : apiClosure X where
  run := apiPass P
  unit := apiPassUnit P
  mono := apiPassMono P
  join := apiPassJoin P

/-!
**Theorem 21.4 · Fixed sets determine the operation.** For any closure C, testing against all its fixed sets recovers C on every input.

**Proof.** Any point passing the tests for S belongs to the closure of S because this closure is fixed and contains S. In reverse, let a point of the closure be given and consider a fixed test containing S. Least extension puts the whole closure of S in this test. Evaluate that inclusion at the point.
-/

theorem apiRecover (C : apiClosure X) (S : apiSet X) :
    (apiByTests (apiFixed C)).run S = C.run S := by
  apply apiExt
  · exact fun _ hx => hx (C.run S) (C.join S) (C.unit S)
  · intro x hx T ht st
    exact (apiLeast C S T ht).mpr st x hx

/-!
**Exercise 21.5 · Does the output qualify?** Find P and S for which at least one eligible test exists but the output of apiPass fails P. Hint. Permit any inhabited collection as a test.

**Solution.** Take the carrier of two Boolean values and begin with the empty set. The set containing only true qualifies. So does the set containing only false. A point passing all tests must equal both values, which is impossible. Thus the output is empty and fails the requirement of inhabitation. To obtain an output satisfying P, the team would need additional hypotheses on the family, for example stability under arbitrary intersections.
-/

theorem apiEmptyIntersection :
    ∃ (P : apiSet Bool → Prop) (S : apiSet Bool),
      (∃ T, P T ∧ apiIncl S T) ∧ ¬ P (apiPass P S) := by
  refine ⟨fun T => ∃ b, T b, fun _ => False, ?_, ?_⟩
  · exact ⟨fun b => b = true, ⟨true, rfl⟩, fun _ h => h.elim⟩
  · rintro ⟨b, hb⟩
    have t := hb (fun x => x = true) ⟨true, rfl⟩
      (fun _ h => h.elim)
    have f := hb (fun x => x = false) ⟨false, rfl⟩
      (fun _ h => h.elim)
    exact Bool.noConfusion (t.symm.trans f)

/-!
# 22. Derivations and semantics

The second team wants to cite how each conclusion was obtained. Let m combine two values of X into a third. The intended conclusions start at seeds and are closed under m. To every proof that x follows from S we would like to attach the right to reason by induction. This suggests an inductive proposition with two constructors. At this stage we seek logical evidence only. An executable recorder of derivation trees would require retaining data in a computational type.

The first implementation is already available. Declare a test admissible when it is stable under m, and use the previous chapter. A proof relating the implementations lets the teams maintain their preferred idioms. In particular an argument by induction can now justify a result whose public statement quantifies over all stable sets.
-/

def apiStable (m : X → X → X) (T : apiSet X) :=
  ∀ a b, T a → T b → T (m a b)

inductive apiGen (m : X → X → X) (S : apiSet X) : X → Prop
  | leaf {x} : S x → apiGen m S x
  | fork {a b} : apiGen m S a → apiGen m S b → apiGen m S (m a b)

/-!
**Lemma 22.1 · The induction principle as a library rule.** Given a stable set containing S, every value generated from S lies in that set.

**Proof.** Induct on the generation evidence. A leaf supplies a generator, hence membership by inclusion. At a fork the two induction hypotheses put the two operands in the target, and stability admits their combination.
-/

theorem apiInduct (m : X → X → X) {S T : apiSet X}
    (base : apiIncl S T) (step : apiStable m T) :
    apiIncl (apiGen m S) T := by
  intro x hx
  induction hx with
  | leaf h => exact base _ h
  | fork _ _ ha hb => exact step _ _ ha hb

/-!
**Theorem 22.2 · Agreement of the implementations.** For every binary operation m and seed collection S, the generated collection equals the collection passing all stable tests for S.

**Proof.** Given a generated value, consider any eligible test. Apply the induction rule with this test as target. To go back, use the generated collection itself as a test. The fork constructor verifies stability and leaves verify the seed inclusion. Every passing value belongs to this particular test.
-/

theorem apiPresentation (m : X → X → X) (S : apiSet X) :
    apiGen m S = (apiByTests (apiStable m)).run S := by
  apply apiExt
  · intro x hx T stable h
    exact apiInduct m h stable x hx
  · intro _ hx
    exact hx (apiGen m S) (fun _ _ ha hb => .fork ha hb)
      (fun _ h => .leaf h)

/-!
## Which side should be public?

A tempting refactor would change every occurrence of apiGen to a call of apiByTests. This would break a proof beginning with induction on a generation hypothesis. A more conservative approach keeps the two names, exports a comparison and places the burden of conversion at the call sites which actually need it. Consider a client requiring an induction rule whose target depends on the point. Such a target is just a predicate, exactly the argument T of apiInduct.

**Corollary 22.3 · Characterizing the models.** A collection is fixed by the stable test closure if and only if it is stable under m.

**Proof.** Assume the fixed condition. For two elements of the collection, build a fork of leaves, transfer it by the agreement theorem and then collapse it by fixedness. Conversely a stable collection can serve as its own test, so any point in its closure belongs to it.
-/

theorem apiFixedStable (m : X → X → X) (T : apiSet X) :
    apiFixed (apiByTests (apiStable m)) T ↔ apiStable m T := by
  constructor
  · intro h a b ha hb
    apply h
    rw [← apiPresentation]
    exact .fork (.leaf ha) (.leaf hb)
  · exact fun h _ hx => hx T h (fun _ ht => ht)

/-!
**Exercise 22.4 · An operation that forgets an operand.** Compute the generated collection for left projection on any carrier and arbitrary seeds. Can the calculation change if the seed set is empty?

**Solution.** Every collection is stable since the first operand is already a member. Apply the induction rule with the seed set as the target, sending each leaf to itself and each fork to the result for its left operand. The other inclusion uses leaves. There is no step requiring a chosen generator, so the result covers empty input unchanged.
-/

theorem apiLeftGen (S : apiSet X) :
    apiGen (fun a _ => a) S = S := by
  apply apiExt
  · refine apiInduct (S := S) _ (fun _ h => h) ?_
    exact fun _ _ ha _ => ha
  · exact fun _ h => .leaf h

/-!
Here the induction proof does less work than an enumeration of all derivations. Every additional generation step has a local explanation for why it adds nothing. Look for such an explanation before introducing a finiteness or decidability assumption into a broadly used signature.
-/

/-!
# 23. A regression suite with arithmetic

How can we tell that a new encoding captures the statement we wanted? A theorem of equivalence detects divergence between two implementations. It is silent about a shared misunderstanding. Try a calculation in a domain where an independent description is available. For addition on natural numbers, start from the single number k and ask which numbers occur at roots of trees.

A tree with one leaf has value k. Joining two trees adds their values, and every tree has a positive number of leaves. These observations suggest the positive multiples of k. Positive here refers to the coefficient. If k is zero all the answers are zero. A common slip is to identify this construction with generation as an additive monoid, where an empty sum supplies a further constructor.

## Choosing the witness

We write the coefficient as n plus one, avoiding a proof field for positivity. An induction that adds one leaf will then have an ordinary zero case. Conversely, adding two coefficients produces another successor. In the first lemma it is useful to choose the index of the resulting successor before asking arithmetic automation to handle reassociation.
-/

def apiMult (k x : Nat) := ∃ n : Nat, x = k * (n + 1)

def apiOne (x : X) : apiSet X := fun y => y = x

/-!
**Lemma 23.1 · Counting leaves from below.** For each natural number k, the collection apiMult k is stable under addition.

**Proof.** Write a and b as k times (i + 1) and k times (j + 1). Distribute in reverse. The combined coefficient equals the successor of (i + j + 1). Thus the predecessor to supply is i plus j plus one. No cancellation of k is used.
-/

theorem apiMultStable (k : Nat) : apiStable Nat.add (apiMult k) := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  refine ⟨i + j + 1, ?_⟩
  change k * (i + 1) + k * (j + 1) = _
  rw [← Nat.mul_add]
  congr 1
  omega

/-!
**Lemma 23.2 · A tree for every coefficient.** For every k and n, the number k times the successor of n can be generated from k by binary addition.

**Proof.** When n is zero, multiplication by one gives k and a single leaf suffices. For the successor step split off a final copy of k by the multiplication recursion. Combine the tree from the induction hypothesis with a fresh leaf at the right. This constructs one particular association even though the membership problem allowed every association.
-/

theorem apiSpine (k n : Nat) :
    apiGen Nat.add (apiOne k) (k * (n + 1)) := by
  induction n with
  | zero =>
    rw [Nat.mul_one]
    exact .leaf rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    exact .fork ih (.leaf rfl)

/-!
**Theorem 23.3 · The exact output.** The additive closure by stable tests of the singleton k consists of the multiples of k with a positive coefficient.

**Proof.** Switch to generation by trees. The multiples contain the seed by the witness zero and are stable by the first lemma. Generation induction gives the upper inclusion. In the other direction unpack the coefficient and use the left-associated tree constructed in the second lemma.
-/

theorem apiAddOutput (k : Nat) :
    (apiByTests (apiStable Nat.add)).run (apiOne k) = apiMult k := by
  rw [← apiPresentation]
  apply apiExt
  · refine apiInduct Nat.add ?_ (apiMultStable k)
    intro x hx
    exact ⟨0, hx.trans (Nat.mul_one k).symm⟩
  · rintro _ ⟨n, rfl⟩
    exact apiSpine k n

/-!
## A negative test and a boundary test

**Example 23.4 · The missing zero.** Zero cannot be generated from three by addition alone.

**Proof.** Convert a putative derivation to the independent description. It implies that zero equals three times a successor. For any natural n, the latter quantity is three times n plus three and hence at least three, a contradiction.
-/

theorem apiNoZero : ¬ apiGen Nat.add (apiOne 3) 0 := by
  rw [apiPresentation, apiAddOutput]
  rintro ⟨n, h⟩
  omega

/-!
**Exercise 23.5 · The misleading test case.** Compute the full output of the generator when k is zero and explain why a test confined to that seed could miss a change adding an empty sum constructor.

**Solution.** Every output is zero times a positive coefficient, hence zero. Zero already occurs as a leaf and therefore gives the reverse inclusion. An empty sum would supply zero again. Combining already generated zeros can only give another zero, so this test cannot expose the new rule. In contrast the preceding example would fail as soon as the empty sum became available.
-/

theorem apiOnlyZero : apiGen Nat.add (apiOne 0) = apiOne 0 := by
  rw [apiPresentation, apiAddOutput]
  apply apiExt
  · rintro _ ⟨n, rfl⟩
    exact Nat.zero_mul (n + 1)
  · intro x hx
    exact ⟨0, hx.trans (Nat.zero_mul 1).symm⟩

/-!
Tests of this kind occupy an interesting niche. The proof apiNoZero has no runtime input. Its value as a regression test comes from checking it against each future version of the definitions. For a review, ask the contributor to predict which test would break under a plausible mistaken edit and why. A suite in which no such prediction can be made may be expressing tautologies of the implementation.

# 24. Locality of finite evidence

A collaborator proposes splitting a giant theory into incrementally larger imports. If a particular conclusion follows from the combined theory, can one stop at a finite stage? The closure axioms alone say little about the size of the evidence used by a proof. The constructors of apiGen say considerably more. Each fork asks for two premises, and a completed derivation has only finitely many leaves.

## Finding a local context

A list is a convenient support. Order and repeated occurrences are harmless. We ask only that each listed point belong to the original seeds and that the conclusion be generated from membership in the list. This formulation avoids a decision procedure for equality on X. It also leaves room for later optimizations such as merging two occurrences of a premise.
-/

def apiOn (l : List X) : apiSet X := fun x => x ∈ l

/-!
**Lemma 24.1 · Changing contexts.** Inclusion of seed collections induces inclusion between their generated collections for a fixed operation.

**Proof.** Rewrite both collections as closures by tests, then apply the monotonicity field. This is the first use of the comparison theorem to import a structural law in the reverse direction.
-/

theorem apiWeaken (m : X → X → X) {S T : apiSet X}
    (h : apiIncl S T) : apiIncl (apiGen m S) (apiGen m T) := by
  rw [apiPresentation, apiPresentation]
  exact (apiByTests (apiStable m)).mono h

/-!
**Theorem 24.2 · Finite support.** For any derivation of x from S there exists a finite list of seeds in S from which x can already be derived.

**Proof.** A leaf needs only the singleton list of its label. At a fork obtain lists for both premises and concatenate them. Membership in the concatenation puts a point in one or the other list, so it belongs to the original seeds. Weaken each premise along the corresponding inclusion into the concatenation, then apply the fork rule. This last weakening matters because the two premises initially have different contexts.
-/

theorem apiSupport {m : X → X → X} {S : apiSet X} {x : X}
    (h : apiGen m S x) :
    ∃ l : List X, apiIncl (apiOn l) S ∧ apiGen m (apiOn l) x := by
  induction h with
  | @leaf a ha =>
    refine ⟨[a], ?_, .leaf (List.mem_singleton.mpr rfl)⟩
    intro y hy
    exact (List.mem_singleton.mp hy).symm ▸ ha
  | fork _ _ ia ib =>
    obtain ⟨l, sl, hl⟩ := ia
    obtain ⟨r, sr, hr⟩ := ib
    refine ⟨l ++ r, ?_, .fork ?_ ?_⟩
    · intro y hy
      exact (List.mem_append.mp hy).elim (sl y) (sr y)
    · refine apiWeaken m (S := apiOn l) ?_ _ hl
      exact fun _ h => List.mem_append.mpr (.inl h)
    · refine apiWeaken m (S := apiOn r) ?_ _ hr
      exact fun _ h => List.mem_append.mpr (.inr h)

/-!
## Passing to a union

Let I index a family of seed collections. Call the family directed here if any two stages are both included in a third stage. We do not require a chosen initial stage. Since every generator proof has a leaf, a derivation itself will supply the stages needed for the argument. With nullary rules the empty family would require separate consideration.
-/

def apiUnion {I : Type} (S : I → apiSet X) : apiSet X :=
  fun x => ∃ i, S i x

def apiDirected {I : Type} (S : I → apiSet X) :=
  ∀ i j, ∃ k, apiIncl (S i) (S k) ∧ apiIncl (S j) (S k)

/-!
**Theorem 24.3 · A single stage suffices.** The collection generated from a directed union is the union of the generated collections.

**Proof.** For the forward inclusion induct on the derivation. At a leaf take the stage witnessing membership in the union. At a fork the two induction hypotheses give two stages. Choose a common larger stage by directedness, weaken both derivations to this stage and combine them. For the reverse inclusion, the seeds of any one stage lie in the union. Weaken the given derivation along this inclusion.
-/

theorem apiAtStage {I : Type} (S : I → apiSet X)
    (dir : apiDirected S) (m : X → X → X) :
    apiGen m (apiUnion S) = apiUnion (fun i => apiGen m (S i)) := by
  apply apiExt
  · intro x hx
    induction hx with
    | leaf h =>
      obtain ⟨i, hi⟩ := h
      exact ⟨i, .leaf hi⟩
    | fork _ _ ia ib =>
      obtain ⟨i, hi⟩ := ia
      obtain ⟨j, hj⟩ := ib
      obtain ⟨k, ik, jk⟩ := dir i j
      exact ⟨k, .fork (apiWeaken m ik _ hi) (apiWeaken m jk _ hj)⟩
  · rintro x ⟨i, hi⟩
    exact apiWeaken m (S := S i) (fun _ h => ⟨i, h⟩) x hi

/-!
**Exercise 24.4 · Recovering a deadline.** Let the imports be indexed by natural numbers and assume that smaller indices supply subsets of larger indices. Given a derivation from their union, exhibit a stage after which the conclusion is available at every stage.

**Solution.** The maximum of two indices bounds both, so the family is directed. Use the single stage theorem to obtain an index i witnessing generation there. For every j at least i use monotonicity of imports and weakening to move the derivation to j. The proof produces an existential deadline. It makes no claim that this particular deadline is minimal.
-/

theorem apiEventually (S : Nat → apiSet X)
    (inc : ∀ i j, i ≤ j → apiIncl (S i) (S j))
    (m : X → X → X) (x : X) (h : apiGen m (apiUnion S) x) :
    ∃ i, ∀ j, i ≤ j → apiGen m (S j) x := by
  have dir : apiDirected S := by
    intro i j
    exact ⟨max i j, inc i _ (Nat.le_max_left i j),
      inc j _ (Nat.le_max_right i j)⟩
  rw [apiAtStage S dir] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun j ij => apiWeaken m (inc i j ij) x hi⟩

/-!
The proof of the single stage theorem could have proceeded by induction on the support list. That route would have needed to explain why we can choose a stage for the empty list or why this case cannot arise. Following the derivation instead makes every required index available where it is needed. The support theorem remains useful for questions about which individual premises can be deleted.
-/

/-!
# 25. Changing the carrier

A representation change often begins with a translation f from one carrier X to another Y. A set of source statements can be pushed forward by taking their translations. A test on target statements can be pulled back by evaluating it on translations. The two operations look almost inverse in a diagram. Assuming that they undo one another leads to a particularly expensive kind of library error. A client may start depending on injectivity or surjectivity that the original design never promised.

Take a translation that sends two distinct spellings of a name to its single canonical spelling. Pulling the image of one spelling back to the source may return both. Conversely, if there are target names without source spellings, pushing a pulled back test forward may lose members. We need a law insensitive to both phenomena.
-/

def apiImage (f : X → Y) (S : apiSet X) : apiSet Y :=
  fun y => ∃ x, S x ∧ f x = y

def apiPre (f : X → Y) (T : apiSet Y) : apiSet X :=
  fun x => T (f x)

/-!
## Moving a map through an inclusion

**Theorem 25.1 · Direct and inverse image.** The image of S under f is included in T precisely when S is included in the inverse image of T.

**Proof.** Each x in S gives a witness for membership of f x in the image. An inclusion of the image into T thus gives the required membership in the inverse image. Conversely, a member of the image has a witness x in S whose translation equals the member. Apply the inverse image condition at x and substitute along this equality.
-/

theorem apiAdj (f : X → Y) (S : apiSet X) (T : apiSet Y) :
    apiIncl (apiImage f S) T ↔ apiIncl S (apiPre f T) := by
  constructor
  · exact fun h x hx => h (f x) ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-!
This equivalence is an adjunction in the inclusion orders. Observe the position of f. A proof about a complicated existential image on the left becomes a statement about a plain substitution in the target on the right. A good direction for a manual rewrite is the one which leaves a membership hypothesis easiest to use. As a general rewrite rule the reverse direction would introduce a new existential in routine inclusions.

**Lemma 25.2 · Comparing images.** If S lies in U, then its image lies in the image of U.

**Proof.** Move the translation across the inclusion by adjunction. A member of S belongs to U, so that very member witnesses that its image lies in the image of U.
-/

theorem apiImageMono (f : X → Y) {S U : apiSet X}
    (h : apiIncl S U) : apiIncl (apiImage f S) (apiImage f U) := by
  refine (apiAdj _ _ _).mpr ?_
  exact fun x hx => ⟨x, h x hx, rfl⟩

/-!
**Proposition 25.3 · Factoring a translation.** For f from X to Y and g from Y to Z, translating the set S successively gives its image under the composite.

**Proof.** A point of the successive image comes with an intermediate witness in the first image. Extract a source point and replace the intermediate witness by its translation. The final equality now gives the needed composite equality. Conversely use the translation of the source witness as the intermediate witness, certified by reflexivity.
-/

theorem apiImageComp (f : X → Y) (g : Y → Z) (S : apiSet X) :
    apiImage g (apiImage f S) = apiImage (fun x => g (f x)) S := by
  apply apiExt
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

/-!
## Locating a necessary assumption

**Exercise 25.4 · Detecting collisions.** Prove that pulling back the direct image returns each source collection unchanged if and only if f is injective. For the hard direction decide which collection would separate a pair of points identified by f.

**Solution.** Given the recovery law and an equality of translations of a and b, start with the singleton containing b. Its image contains the translation of a with witness b. Recovery puts a in the singleton, giving the desired equality. Conversely, given injectivity, a point in the pullback shares its translation with a witness in the original set. Injectivity identifies them, so the point belongs. Each member of the original set supplies its own witness for the reverse inclusion.
-/

theorem apiDetectCollision (f : X → Y) :
    (∀ S, apiPre f (apiImage f S) = S) ↔
      (∀ a b, f a = f b → a = b) := by
  constructor
  · intro law a b h
    have mem : apiPre f (apiImage f (apiOne b)) a :=
      ⟨b, rfl, h.symm⟩
    rw [law] at mem
    exact mem
  · intro inj S
    apply apiExt
    · rintro x ⟨y, hy, h⟩
      exact inj y x h ▸ hy
    · exact fun x hx => ⟨x, hx, rfl⟩

/-!
The result gives a reason for declining a proposed library shortcut. Any rule replacing this round trip by the identity across all sets would silently impose injectivity. A client processing alternate spellings is exactly where that hypothesis would fail. The adjunction remains usable in that client.

# 26. Two contracts for a translation

A contributor to the logic library wants to transport proofs from X to Y. If a conclusion follows from S, its translation should follow from the translations of S. A contributor implementing a validator thinks in the reverse direction. The inverse image of every closed theory should be closed. Which contributor must change their interface?

Equip X and Y with closures C and D. We call the first requirement preservation of consequences and the second continuity. Neither requires an inverse function. In developing the equivalence, pay attention to the first place where idempotence enters. It tells us how far the same proof can be moved down the hierarchy of assumptions.
-/

def apiPreserves (C : apiClosure X) (D : apiClosure Y)
    (f : X → Y) :=
  ∀ S, apiIncl (apiImage f (C.run S)) (D.run (apiImage f S))

def apiContinuous (C : apiClosure X) (D : apiClosure Y)
    (f : X → Y) :=
  ∀ T, apiFixed D T → apiFixed C (apiPre f T)

/-!
**Theorem 26.1 · From consequences to tests.** A translation preserving consequences is continuous.

**Proof.** Let T be fixed. To show its inverse image fixed, move f to the left of the required inclusion by adjunction. Preservation puts the image of the closure inside the closure of the image of the inverse image. The latter image already lies in T by the identity inclusion under adjunction. Since T is fixed, least extension brings its entire closure into T.
-/

theorem apiToTests {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) : apiContinuous C D f := by
  intro T fixed
  apply (apiAdj f (C.run (apiPre f T)) T).mp
  refine apiThrough (h (apiPre f T)) ?_
  apply (apiLeast D _ T fixed).mpr
  exact (apiAdj _ _ _).mpr (fun _ hx => hx)

/-!
**Theorem 26.2 · From tests to consequences.** Every continuous translation preserves consequences.

**Proof.** For the target test choose the closure of the image of S. This test is fixed by idempotence of D. Pull it back by continuity. Every seed passes the pulled back test by extensivity of D on the image. Least extension for C puts every consequence of S in the pullback. The adjunction translates this to the preservation law.
-/

theorem apiToProofs {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiContinuous C D f) : apiPreserves C D f := by
  intro S
  refine (apiAdj _ _ _).mpr ?_
  refine (apiLeast C _ _ (h _ (D.join (apiImage f S)))).mpr ?_
  exact (apiAdj _ _ _).mp (D.unit (apiImage f S))

/-!
## Trading interfaces in a proof

The first argument needs monotonicity of D together with the supplied fixed hypothesis. It never constructs a new fixed set. The second does construct one. This is where weakening the package to a single round of consequence finding would create a gap. More tactically, the theorem apiToTests lets a developer choose the easier language for composition.

**Proposition 26.3 · Multiple translations.** If f preserves consequences from C to D and g from D to E, then their composite preserves consequences from C to E.

**Proof.** Convert both assumptions to continuity. A fixed test in the final carrier pulls back to a fixed test in the middle carrier, which pulls back to a fixed test in the first. This double substitution is the inverse image along the composite by definition. Convert back to preservation.
-/

theorem apiPipeline {C : apiClosure X} {D : apiClosure Y}
    {E : apiClosure Z} {f : X → Y} {g : Y → Z}
    (h : apiPreserves C D f) (k : apiPreserves D E g) :
    apiPreserves C E (fun x => g (f x)) := by
  apply apiToProofs
  intro T ht
  exact apiToTests h (apiPre g T) (apiToTests k T ht)

/-!
**Exercise 26.4 · An operation preserving map.** Let m and n be binary operations on X and Y. Assume f takes each combination by m to the corresponding combination by n. Show that f preserves consequences for the stable test closures. Try to avoid induction on derivations.

**Solution.** A fixed target test is stable under n. Given two members of its inverse image, their images are members of the target test and their combination by n belongs to it. Replace that combination by the image of the corresponding m combination. This is stability of the inverse image. Convert stability to fixedness and use the implication from continuity to preservation.
-/

theorem apiOpPreserves (m : X → X → X) (n : Y → Y → Y) (f : X → Y)
    (law : ∀ a b, f (m a b) = n (f a) (f b)) :
    apiPreserves (apiByTests (apiStable m))
      (apiByTests (apiStable n)) f := by
  apply apiToProofs
  intro T ht
  refine (apiFixedStable m _).mpr ?_
  intro a b ha hb
  change T (f (m a b))
  rw [law]
  exact (apiFixedStable _ _).mp ht _ _ ha hb

/-!
A design review can now focus on how the translation is provided. A generic consumer may accept any consequence preserving map. A producer of algebraic examples can prove the equation for a binary operation. Each producer knows one bridge into the common interface, and each consumer knows only that interface. The number of direct interactions to maintain can be far smaller than the number of useful producer and consumer pairs.
-/

/-!
# 27. When preservation becomes exact

A compiler of algebraic expressions encodes leaves by a function f and combines encoded expressions by n. The original expressions use an operation m. The operation equation in Exercise 26.4 says that evaluation commutes with translation at a single node. Induction or continuity therefore transports consequences. A reviewer asks a sharper question. If one starts on the target side and freely combines the translated leaves, can this produce a value that no source expression ever had?

For the binary operations just considered, the answer follows by lifting a pair of image witnesses at a time. It is important that the target has just the operations covered by the lifting argument. A validator that additionally admits a special constant could introduce values without a source. We isolate the missing implication before specializing.

## Detecting equality at the boundary

Write C and D for the closures and suppose f preserves consequences. The image of the source closure already contains the translated seeds. The key question is whether taking consequences on the target side can move outside this image.

**Theorem 27.1 · Exactness criterion.** For a consequence preserving map f, the image of the closure of S equals the closure of the image of S if and only if the image of the closure is fixed in the target.

**Proof.** If equality holds, substitute the target closure for the image. The join field proves fixedness. Conversely, preservation supplies one inclusion. The other follows from least extension into the fixed image, since extensivity on S followed by monotonicity of direct image supplies the required inclusion on generators.
-/

theorem apiExactCriterion {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S : apiSet X) :
    apiImage f (C.run S) = D.run (apiImage f S) ↔
      apiFixed D (apiImage f (C.run S)) := by
  constructor
  · intro e
    rw [e]
    exact D.join _
  · intro fixed
    exact apiExt (h S)
      ((apiLeast D _ _ fixed).mpr (apiImageMono f (C.unit S)))

/-!
**Lemma 27.2 · Pairing witnesses.** Suppose f takes m combinations to n combinations. The direct image of any m stable collection is n stable.

**Proof.** For each of two elements in the image, take a source witness. Combine these witnesses by m. The result belongs to the source collection by stability, and its image is the required n combination by the operation equation. The two choices were local to a single proof of membership.
-/

theorem apiStableImage (m : X → X → X) (n : Y → Y → Y)
    (f : X → Y) (law : ∀ a b, f (m a b) = n (f a) (f b))
    (T : apiSet X) (stable : apiStable m T) :
    apiStable n (apiImage f T) := by
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨m a b, stable a b ha hb, law a b⟩

/-!
**Theorem 27.3 · Translation of the generated collection.** Under the operation equation, the direct image of all m generated elements equals the set of n generated elements from the translated seeds.

**Proof.** Move both generated sets to their test descriptions. The translation preserves consequences by Exercise 26.4. By the exactness criterion it remains to show that the image of the source closure is fixed. The source closure is fixed by idempotence and hence stable. The previous lemma gives stability of its image, equivalent to the desired fixedness.
-/

theorem apiGenImage (m : X → X → X) (n : Y → Y → Y)
    (f : X → Y) (law : ∀ a b, f (m a b) = n (f a) (f b))
    (S : apiSet X) :
    apiImage f (apiGen m S) = apiGen n (apiImage f S) := by
  rw [apiPresentation, apiPresentation]
  apply (apiExactCriterion (apiOpPreserves m n f law) S).mpr
  refine (apiFixedStable n _).mpr ?_
  apply apiStableImage m n f law
  exact (apiFixedStable m _).mp
    ((apiByTests (apiStable m)).join S)

/-!
## Testing two compilers on generators

**Exercise 27.4 · Uniqueness on generated inputs.** Let f and g both satisfy the operation equation for m and n. Prove that if they agree on S they agree on all elements generated from S. Can agreement on all of X be inferred without another hypothesis?

**Solution.** Use the equalizer, the predicate saying that f and g take equal values at the input. It contains S. To establish stability, expand f and g at a combined input, then rewrite each of the two operands using the given equalities. Induction puts every generated element in the equalizer. A further assumption that every element is generated would give global agreement. The example below explains the need for some restriction.
-/

theorem apiAgreeGen (m : X → X → X) (n : Y → Y → Y)
    (f g : X → Y) (hf : ∀ a b, f (m a b) = n (f a) (f b))
    (hg : ∀ a b, g (m a b) = n (g a) (g b))
    (S : apiSet X) (base : ∀ x, S x → f x = g x) :
    ∀ x, apiGen m S x → f x = g x := by
  refine apiInduct m (T := fun x => f x = g x) base ?_
  intro a b ha hb
  change f (m a b) = g (m a b)
  rw [hf, hg, ha, hb]

/-!
**Counterexample 27.5 · An invisible discrepancy.** There are two Boolean maps preserving left projection and agreeing on every element generated by false, yet disagreeing on true.

**Proof.** Use the identity and the constant false map. Preserving left projection reduces to reflexivity for both. The collection generated by false contains just false by Exercise 22.4. The maps agree there, whereas true and false have distinct constructors.
-/

theorem apiDisagree :
    ∃ f g : Bool → Bool,
      (∀ a b, f ((fun x _ => x) a (b : Bool)) = f a) ∧
      (∀ a b, g ((fun x _ => x) a (b : Bool)) = g a) ∧
      (∀ x, apiGen (fun a _ => a) (apiOne false) x → f x = g x) ∧
      f true ≠ g true := by
  refine ⟨id, fun _ => false, fun _ _ => rfl, fun _ _ => rfl,
    ?_, by decide⟩
  rw [apiLeftGen]
  exact fun _ h => h

/-!
# 28. Transporting an implementation

Imagine replacing the carrier of a closure library by indexed entries in a table. Each old value has a unique entry, and decoding the entry recovers that value. Can the rest of the closure package be transported automatically? Denote encoding by f and decoding by g. To answer whether a target value y belongs to the transported closure of T, pull T back along f, close it in the old library, then test the decoded value g y.

**Figure 28 · Changing carrier.** Writing a closed computation in the new coordinates requires a conversion of the argument and a conversion of the result. Here T is the new predicate and f maps old values to new ones.

The directions in the definition are easy to reverse. We choose names for the two inverse laws that mention the carrier where the round trip begins. Both laws look inevitable if one starts with a bijection. We shall discover which proof consumes each one by keeping the laws separate.

## An explicit construction
-/

def apiMove (C : apiClosure X) (f : X → Y) (g : Y → X)
    (T : apiSet Y) : apiSet Y :=
  apiPre g (C.run (apiPre f T))

/-!
**Lemma 28.1 · Transport of extensivity.** If encoding after decoding returns every target value, then every member of T belongs to the transported collection.

**Proof.** A member y of T has its reencoded value in T by the stated equation. This puts g y in the pullback of T along f. Apply extensivity in the old library and read the result at g y.
-/

theorem apiMoveUnit (C : apiClosure X) (f : X → Y) (g : Y → X)
    (target : ∀ y, f (g y) = y) (T : apiSet Y) :
    apiIncl T (apiMove C f g T) := by
  intro y hy
  apply C.unit (apiPre f T) (g y)
  change T (f (g y))
  rw [target]
  exact hy

/-!
**Lemma 28.2 · Transport of monotonicity.** For arbitrary encoding and decoding functions, inclusion of T in U entails inclusion of their transported collections.

**Proof.** Apply the inclusion to each encoded value to see that the two pullbacks are ordered. Monotonicity of C gives an inclusion between their closures. Evaluating this inclusion at each decoded value proves the assertion. Neither round trip appears.
-/

theorem apiMoveMono (C : apiClosure X) (f : X → Y) (g : Y → X)
    {T U : apiSet Y} (h : apiIncl T U) :
    apiIncl (apiMove C f g T) (apiMove C f g U) := by
  have lift : apiIncl (apiPre f T) (apiPre f U) :=
    fun x => h (f x)
  exact fun y => C.mono lift (g y)

/-!
**Lemma 28.3 · Transport of collapse.** If decoding after encoding returns every source value, then applying the transported operation twice gives a subset of the first result.

**Proof.** Examine the argument to the outer source closure in the double application. It is the inverse image under f of the transported collection. At a point x this states that g applied to f x lies in the first source closure. Rewrite that round trip to x. By monotonicity the outer closure therefore lies in a double source closure. Apply the join law of C and evaluate at a decoded value.
-/

theorem apiMoveJoin (C : apiClosure X) (f : X → Y) (g : Y → X)
    (source : ∀ x, g (f x) = x) (T : apiSet Y) :
    apiIncl (apiMove C f g (apiMove C f g T)) (apiMove C f g T) := by
  have lift : apiIncl (apiPre f (apiMove C f g T))
      (C.run (apiPre f T)) := by
    intro x hx
    change C.run (apiPre f T) (g (f x)) at hx
    rw [source] at hx
    exact hx
  exact fun y h => C.join _ (g y) (C.mono lift (g y) h)

/-!
## Assembling the translated record

Each projection can now be implemented by a lemma with a restricted parameter list. These signatures are sufficient conditions. They leave open the possibility of weaker conditions on a particular C. In particular the transport of a constant operation may be much less sensitive to the maps.
-/

def apiTransport (C : apiClosure X) (f : X → Y) (g : Y → X)
    (source : ∀ x, g (f x) = x) (target : ∀ y, f (g y) = y) :
    apiClosure Y where
  run := apiMove C f g
  unit := apiMoveUnit C f g target
  mono := apiMoveMono C f g
  join := apiMoveJoin C f g source

/-!
**Exercise 28.4 · The compatibility lemma.** For the transported operation, show that closing T in the new library and pulling back along f gives the same result as pulling back T first and closing in the old library. State the smallest set of round trip hypotheses used by your argument.

**Solution.** At any source point x, pulling back the new result asks about the old closure at g applied to f x. By the source round trip this is the old closure at x, giving pointwise equality and hence equality of predicates. The calculation can be stated directly for apiMove, so the target round trip is absent from the signature.
-/

theorem apiMoveSquare (C : apiClosure X) (f : X → Y) (g : Y → X)
    (source : ∀ x, g (f x) = x) (T : apiSet Y) :
    apiPre f (apiMove C f g T) = C.run (apiPre f T) := by
  funext x
  change C.run (apiPre f T) (g (f x)) = _
  rw [source]

/-!
For an actual migration, publish the square in the direction in which old results are to discharge new obligations. For example, a test of the new closure at an encoded input becomes an old closure query by applying this equality at that input. Requiring a client to unfold the nested pullbacks every time would defeat the purpose of the transport constructor.
-/

/-!
# 29. Quotienting presentations

A repository has accumulated many presentations of the same theory. Authors ask to write lemmas that cannot distinguish presentations defining the same closed collection. One answer is to replace each presentation by its closure. A second is to hide the actual presentation behind an equivalence relation. These answers lead to different interfaces for constructing objects and for defining maps out of them.

Use the relation which identifies S and T when their closures are equal. Its reflexivity, symmetry and transitivity are those of equality applied to closures. We use Lean's Quot constructor, which accepts even a raw relation, together with its introduction map Quot.mk, equality rule Quot.sound and eliminator Quot.lift. A function on representatives can be lifted when supplied with a proof that related inputs give equal outputs. This proof is the precise point where the maintenance cost of a quotient appears.

## Two representations
-/

def apiRel (C : apiClosure X) (S T : apiSet X) := C.run S = C.run T

def apiTheory (C : apiClosure X) := Quot (apiRel C)

def apiClass (C : apiClosure X) (S : apiSet X) : apiTheory C :=
  Quot.mk (apiRel C) S

def apiNormal (C : apiClosure X) : apiTheory C → apiSet X :=
  Quot.lift C.run (fun _ _ h => h)

/-!
**Lemma 29.1 · Computing a normal form.** Normalizing the class of S yields the closure of S.

**Proof.** The lift applied to a class constructor computes by applying the original function to the representative. The function here is the run field of C. The compatibility argument is needed when defining the lift and plays no part in this computation.
-/

theorem apiNormalClass (C : apiClosure X) (S : apiSet X) :
    apiNormal C (apiClass C S) = C.run S := by
  rfl

/-!
**Theorem 29.2 · Exactly the intended identifications.** Two classes coincide precisely when the closures of their representatives are equal.

**Proof.** In one direction apply normalization to an equality of classes. Computation on each side gives equality of closures. In the other direction, equality of closures is the relation used to form the quotient. Its equality rule therefore identifies the two classes.
-/

theorem apiClassEq (C : apiClosure X) (S T : apiSet X) :
    apiClass C S = apiClass C T ↔ C.run S = C.run T := by
  constructor
  · intro h
    exact congrArg (apiNormal C) h
  · intro h
    exact Quot.sound (r := apiRel C) h

/-!
A common mistake is to invoke a converse of the quotient equality rule for an arbitrary relation. Two successive uses of the rule and transitivity of equality may already identify endpoints missing from the original relation. In this proof a separating observation, normalization, explains why there are no unintended identifications.

**Proposition 29.3 · Closed output.** Every normal form is fixed.

**Proof.** Induct on the quotient value. For a representative S the goal is that the closure of S is fixed. This is the join law. The induction is into a proposition, so we need no choice of representatives for a data producing function.
-/

theorem apiNormalFixed (C : apiClosure X) (q : apiTheory C) :
    apiFixed C (apiNormal C q) := by
  refine Quot.inductionOn q ?_
  intro S
  exact C.join S

/-!
**Proposition 29.4 · The other round trip.** Returning the normal form of a theory to the quotient recovers that theory.

**Proof.** By quotient induction take a representative S. We need equality of the classes of its closure and of S. By the equality criterion it suffices to identify the double closure with the single closure. Use fixedness of the single closure and Lemma 20.1.
-/

theorem apiClassNormal (C : apiClosure X) (q : apiTheory C) :
    apiClass C (apiNormal C q) = q := by
  refine Quot.inductionOn q ?_
  intro S
  exact (apiClassEq C (C.run S) S).mpr
    ((apiFixedEq C _).mp (C.join S))

/-!
## A public equality test

**Exercise 29.5 · Injectivity without representatives.** Show that two arbitrary theories with equal normal forms are equal. The client doing this comparison has access only to apiClass, apiNormal and their round trip.

**Solution.** Pass from the first theory to the class of its normal form by the inverse round trip equality. Apply the class constructor to the supplied equality of normal forms. Then use the round trip in the forward direction at the second theory. No use of quotient induction or a chosen representative occurs in this client.
-/

theorem apiNormalInj (C : apiClosure X) {p q : apiTheory C}
    (h : apiNormal C p = apiNormal C q) : p = q := by
  calc
    p = apiClass C (apiNormal C p) := (apiClassNormal C p).symm
    _ = apiClass C (apiNormal C q) := congrArg (apiClass C) h
    _ = q := apiClassNormal C q

/-!
The normal representation gives immediate access to the pointwise test of membership. The quotient representation gives a useful obligation when adding a new observation. It forces the implementer to state why the observation should survive a change of generators. We shall use both features when we move a client across this boundary.

**Lemma 29.6 · Induction at the public interface.** Let P be a property of theories. If P holds at the class of each collection of seeds, then it holds at an arbitrary theory.

**Proof.** Use quotient induction with the given motive P. The obligation at a representative S is the supplied case for the class of S, since the class constructor unfolds to quotient introduction.
-/

theorem apiTheoryInd (C : apiClosure X) (q : apiTheory C)
    {P : apiTheory C → Prop} (step : ∀ S, P (apiClass C S)) :
    P q := by
  exact Quot.inductionOn q step

/-!
By stating induction in terms of apiClass we control the expression seen by later rewrite tactics. A bare quotient induction would expose Quot.mk in each goal. A theorem formulated using apiClass may then fail to match until we adjust the goal or unfold a definition. One short induction rule avoids this problem in every later proof by representatives.

# 30. Merging theories

Two files can define the same theory and contribute to different larger developments. A build tool would like to merge their contents with other files. Can it do so using just the theories? Literal union is a reasonable operation on lists of generators. For closed collections a union may fail to be closed, since a rule can combine one fact from each input.

Start on the side of ordinary collections. Let the merged result be the closure of the union. A client wants an elimination rule. To send a merge into a fixed target, show that each part goes there. Such a rule says nothing about the implementation of closure or the encoding of the union. It also suggests exactly how to prove independence of generators.

## The upper bound test
-/

def apiEither (S T : apiSet X) : apiSet X := fun x => S x ∨ T x

def apiMerge (C : apiClosure X) (S T : apiSet X) :=
  C.run (apiEither S T)

/-!
**Lemma 30.1 · Testing a merge.** A merge of S and T is included in a fixed collection U if and only if S and T are each included in U.

**Proof.** By least extension the condition is inclusion of the union into U. Restrict this inclusion to each input using the corresponding injection into the disjunction. In the reverse direction distinguish which disjunct supplied membership, then use the appropriate inclusion.
-/

theorem apiMergeTest (C : apiClosure X) (S T U : apiSet X)
    (fixed : apiFixed C U) :
    apiIncl (apiMerge C S T) U ↔ apiIncl S U ∧ apiIncl T U := by
  unfold apiMerge
  rw [apiLeast C _ U fixed]
  constructor
  · intro h
    exact ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩
  · exact fun h x hx => hx.elim (h.1 x) (h.2 x)

/-!
**Lemma 30.2 · Separating fixed outputs.** Suppose A and B are fixed and give equivalent inclusion tests against every fixed target. Then A equals B.

**Proof.** Use B as target. Since B is contained in itself, transfer across the equivalence to obtain inclusion of A in B. Then use A as target and transfer its identity inclusion in the other direction. Combine by extensionality.
-/

theorem apiSeparate (C : apiClosure X) {A B : apiSet X}
    (ha : apiFixed C A) (hb : apiFixed C B)
    (tests : ∀ U, apiFixed C U → (apiIncl A U ↔ apiIncl B U)) :
    A = B := by
  exact apiExt ((tests B hb).mpr (fun _ h => h))
    ((tests A ha).mp (fun _ h => h))

/-!
**Theorem 30.3 · Independence of generators.** Replacing both inputs of a merge by their closures leaves the result unchanged.

**Proof.** Both outputs are closures, hence fixed. Separate them by a fixed target U. The two merge tests reduce the comparison to the two component inclusions. In each component, inclusion of a closure in U is equivalent to inclusion of its generators by least extension. The two tests now coincide.
-/

theorem apiMergeClosed (C : apiClosure X) (S T : apiSet X) :
    apiMerge C (C.run S) (C.run T) = apiMerge C S T := by
  refine apiSeparate C (C.join _) (C.join _) ?_
  intro U hu
  rw [apiMergeTest C _ _ U hu, apiMergeTest C _ _ U hu,
    apiLeast C S U hu, apiLeast C T U hu]

/-!
## Two components interacting

**Exercise 30.4 · A union that loses a conclusion.** Work with addition on natural numbers. Show that the collections of positive multiples of two and of three are both stable and that their union is unstable. Which small number witnesses the failure?

**Solution.** Stability of each part follows from Lemma 23.1. Two belongs to the first part and three to the second, each with predecessor index zero. Their sum five is neither twice a positive number nor three times one. Indeed, the first possibility would make five even and the second would leave remainder zero upon division by three. This excludes both disjuncts required by stability.
-/

theorem apiMixedFacts :
    apiStable Nat.add (apiMult 2) ∧ apiStable Nat.add (apiMult 3) ∧
      ¬ apiStable Nat.add (apiEither (apiMult 2) (apiMult 3)) := by
  refine ⟨apiMultStable 2, apiMultStable 3, ?_⟩
  intro h
  have five := h 2 3 (.inl ⟨0, rfl⟩) (.inr ⟨0, rfl⟩)
  change apiMult 2 5 ∨ apiMult 3 5 at five
  rcases five with ⟨i, hi⟩ | ⟨j, hj⟩ <;> omega

/-!
**Exercise 30.5 · One redundant input.** Suppose S lies in the closure of T. Show that merging S and T returns precisely the closure of T.

**Solution.** For the upper inclusion, test against the closure of T. The given assumption discharges the first component and extensivity the second. For the lower inclusion apply monotonicity to the inclusion of T into the union. The two arguments use different directions of the order and fit together by extensionality.
-/

theorem apiRedundant (C : apiClosure X) {S T : apiSet X}
    (h : apiIncl S (C.run T)) : apiMerge C S T = C.run T := by
  apply apiExt
  · exact (apiMergeTest C S T _ (C.join T)).mpr ⟨h, C.unit T⟩
  · exact C.mono (S := T) (T := apiEither S T) (fun _ hx => .inr hx)

/-!
A computational team could use a certificate of redundancy to suppress processing S altogether in this particular merge. The proof concerns the resulting collection of consequences. It does not permit discarding information about ownership, naming, diagnostics or execution cost. A separate observation of any of those fields would require a stronger notion of equality than apiRel.
-/

/-!
# 31. Composing two passes

The maintainer now proposes a different optimization. Two sets of rules govern the same carrier. Each has a trusted closure routine. Run one routine to completion, then the other to completion, and declare the job done. A binary merge of inputs and a combination of two rule systems are quite different problems. In the second problem even the operation proposed as the new closure still owes us a proof of idempotence.

Write C after D for the operation that first applies D and then C. The result is certainly fixed by C. The problem is whether the last application of C can destroy fixedness under D. There are two ways to specify compatibility. One speaks the language of invariants and one compares the two orders of execution. The second will need only an inequality.

## The order matters

We use a relation called apiExchange. It requires that D after C be included in C after D on every input. To remember which side should be larger, ask which proposed order of execution is meant to provide all the answers. That order goes on the right of the inclusion.
-/

def apiRespects (C D : apiClosure X) :=
  ∀ T, apiFixed D T → apiFixed D (C.run T)

def apiExchange (C D : apiClosure X) :=
  ∀ S, apiIncl (D.run (C.run S)) (C.run (D.run S))

/-!
**Theorem 31.1 · Exchange and invariant preservation.** C preserves fixedness under D if and only if D after C is included in C after D on every input.

**Proof.** Assume preservation. For each S the collection D applied to S is fixed under D. Hence applying C to that collection gives another D fixed collection. It contains C applied to S by monotonicity of C and extensivity of D. Least extension under D gives the exchange inclusion. In reverse take a D fixed T and apply exchange at T. The right side lies in C applied to T by monotonicity of C using fixedness of T. The resulting inclusion states fixedness of the output under D.
-/

theorem apiExchangeIff (C D : apiClosure X) :
    apiRespects C D ↔ apiExchange C D := by
  constructor
  · intro h S
    have fixed := h (D.run S) (D.join S)
    exact (apiLeast D _ _ fixed).mpr (C.mono (D.unit S))
  · intro h T fixed
    exact apiThrough (h T) (C.mono fixed)

/-!
**Lemma 31.2 · Collapsing the composite.** Under invariant preservation, applying C after D twice gives a subset of applying it once.

**Proof.** After one pass the output is fixed by D by the hypothesis on C and idempotence of D. Thus the second application of D yields a subset of the first output. Apply monotonicity of C and collapse the resulting two adjacent applications of C.
-/

theorem apiCollapse (C D : apiClosure X) (h : apiRespects C D)
    (S : apiSet X) :
    apiIncl (C.run (D.run (C.run (D.run S)))) (C.run (D.run S)) := by
  exact apiThrough (C.mono (h _ (D.join S))) (C.join _)

/-!
**Theorem 31.3 · Necessity of the exchange condition.** Suppose applying C after D twice always yields a subset of the single pass. Then the exchange condition holds.

**Proof.** Start from D applied to the C closure of S. First enlarge S inside the expression to its D closure by two uses of monotonicity. Then insert an outer C by extensivity. We have obtained exactly the double pass. The assumed collapse gives the right side of exchange. Together with the preceding results this proves that one sided exchange is necessary and sufficient for collapse.
-/

theorem apiMustExchange (C D : apiClosure X)
    (h : ∀ S, apiIncl (C.run (D.run (C.run (D.run S))))
      (C.run (D.run S))) : apiExchange C D := by
  intro S
  refine apiThrough (D.mono (C.mono (D.unit S))) ?_
  exact apiThrough (C.unit _) (h S)

/-!
## Building the composite

Extensivity of the proposed operation follows by two applications of extensivity, and monotonicity by two applications of monotonicity. We can now supply all fields of the desired constructor. A caller able to show exchange may use Theorem 31.1 to supply the compatibility argument.
-/

def apiComposite (C D : apiClosure X) (h : apiRespects C D) :
    apiClosure X where
  run := fun S => C.run (D.run S)
  unit := fun S => apiThrough (D.unit S) (C.unit _)
  mono := fun inc => C.mono (D.mono inc)
  join := apiCollapse C D h

/-!
**Exercise 31.4 · Characterizing the output theories.** Show that fixed sets of this composite are precisely the sets fixed by both component operations. Identify which use of the compatibility assumption is essential for stating your result in terms of bundled closures.

**Solution.** If the composite sends T into T, monotonicity puts C applied to T inside the composite, and extensivity of C puts D applied to T there too. Hence both are included in T. Conversely if both are included in T, apply C to the inclusion expressing D fixedness and then use C fixedness. The compatibility assumption is used to construct the closure record. Neither implication between the individual membership conditions needs it.
-/

theorem apiCompositeFixed (C D : apiClosure X) (h : apiRespects C D)
    (T : apiSet X) :
    apiFixed (apiComposite C D h) T ↔
      apiFixed C T ∧ apiFixed D T := by
  constructor
  · intro fixed
    exact ⟨apiThrough (C.mono (D.unit T)) fixed,
      apiThrough (C.unit (D.run T)) fixed⟩
  · exact fun pair => apiThrough (C.mono pair.2) pair.1

/-!
**Corollary 31.5 · Agreement with testing.** Under compatibility, a single pass yields the same closure as testing against the collections fixed by both C and D.

**Proof.** The previous exercise gives a pointwise equivalence between the predicate of being fixed by both and the fixed predicate of the composite. Apply propositional and function extensionality. After replacement use the recovery theorem for the composite.
-/

theorem apiBothTests (C D : apiClosure X) (h : apiRespects C D)
    (S : apiSet X) :
    (apiByTests (fun T => apiFixed C T ∧ apiFixed D T)).run S =
      C.run (D.run S) := by
  have e : (fun T => apiFixed C T ∧ apiFixed D T) =
      apiFixed (apiComposite C D h) := by
    funext T
    exact propext (apiCompositeFixed C D h T).symm
  rw [e]
  exact apiRecover (apiComposite C D h) S

/-!
The test construction gives a specification for a combined library even when the optimization fails. A fast implementation need only be shown to have the same fixed collections, provided it has already been shown to be a closure. Without the latter proviso one could accidentally certify a single pass with the right fixed points and the wrong answers away from them.

# 32. A counterexample to one pass

Here is a small review artifact for a pull request that proposes to reorder two routines. Values are natural numbers. The first rule can add one when zero is present. The second can add two when one is present. Retain all old facts. Each routine is already a closure. Starting with zero, running the second routine before the first misses two. The resulting collection even fails to be fixed under the second routine.

We want the example to do more than refute a universal statement. It should identify the correct order and certify that order for every input. We therefore develop a constructor for a single implication with arbitrary endpoints, then specialize it. This avoids two nearly identical implementations that could drift apart during maintenance.

## A constructor with one rule
-/

def apiFire (a b : X) (S : apiSet X) : apiSet X :=
  fun x => S x ∨ (S a ∧ x = b)

/-!
**Lemma 32.1 · The trigger survives unchanged.** If a belongs to the result of firing the rule from a to b, then a was already present in the input.

**Proof.** Either a was retained directly or it was obtained by firing the rule. The latter evidence includes membership of the trigger a in the input. Even if a equals b, both branches provide the desired membership.
-/

theorem apiTrigger (a b : X) (S : apiSet X) :
    apiFire a b S a → S a := by
  exact fun h => h.elim id And.left

/-!
**Proposition 32.2 · A single implication saturates immediately.** The operation apiFire is extensive, monotone and collapses a double application.

**Proof.** A seed is admitted by the first disjunct. To increase the input, transport either the retained point or the trigger using the inclusion, leaving the equality to b unchanged. For collapse a retained point is already in the first output. A new point has a trigger in that output, hence in the original input by the previous lemma, so the point belongs to the first output as well.
-/

theorem apiFireLaws (a b : X) :
    (∀ S, apiIncl S (apiFire a b S)) ∧
    (∀ S T, apiIncl S T → apiIncl (apiFire a b S) (apiFire a b T)) ∧
    (∀ S, apiIncl (apiFire a b (apiFire a b S))
      (apiFire a b S)) := by
  refine ⟨fun _ _ h => .inl h, ?_, ?_⟩
  · rintro S T h x (hx | ⟨ha, e⟩)
    · exact .inl (h _ hx)
    · exact .inr ⟨h _ ha, e⟩
  · rintro S x (hx | ⟨ha, e⟩)
    · exact hx
    · exact .inr ⟨apiTrigger _ _ _ ha, e⟩

/-!
Package these laws, then choose the two specific implications. Giving names to the individual routines makes their order visible even when arguments to the composite are inferred from a type.
-/

def apiRule (a b : X) : apiClosure X where
  run := apiFire a b
  unit := (apiFireLaws a b).1
  mono := (apiFireLaws a b).2.1 _ _
  join := (apiFireLaws a b).2.2

def apiEarly := apiRule 0 1

def apiLate := apiRule 1 2

/-!
**Example 32.3 · One valid order.** Running the late rule preserves fixedness under the early rule. Consequently early followed by late implements the closure for the two rules together.

**Proof.** Suppose a collection T is fixed under the early rule and apply the late rule. To check early fixedness again, a retained point causes no problem. For a new one we need a zero in the output of the late rule. This zero must already belong to T, since the only possible new point was two. Thus one belonged to T by its early fixedness and is retained by the late rule. Corollary 31.5 now applies.
-/

theorem apiGoodOrder : apiRespects apiLate apiEarly := by
  intro T fixed x hx
  rcases hx with hold | ⟨zero, eq⟩
  · exact hold
  · have z : T 0 := by
      rcases zero with h | ⟨_, bad⟩
      · exact h
      · exact False.elim (Nat.zero_ne_add_one 1 bad)
    exact .inl (fixed x (.inr ⟨z, eq⟩))

/-!
## A witness for the failed order

**Counterexample 32.4 · Strict one sided exchange.** Starting with the singleton zero, the order early then late includes two, whereas late then early omits it.

**Proof.** In the first order zero triggers one and the resulting one triggers two. In the reverse order two could only be retained by the last step, since two differs from one. The initial late step would then require either two or one in the singleton zero. Both alternatives contradict the distinctness of these numerals.
-/

theorem apiBadOrder :
    apiLate.run (apiEarly.run (apiOne 0)) 2 ∧
      ¬ apiEarly.run (apiLate.run (apiOne 0)) 2 := by
  constructor
  · exact .inr ⟨.inr ⟨rfl, rfl⟩, rfl⟩
  · intro h
    rcases h with (h2 | ⟨h1, _⟩) | ⟨_, h21⟩
    · exact (by decide : (2 : Nat) ≠ 0) h2
    · exact (by decide : (1 : Nat) ≠ 0) h1
    · exact (by decide : (2 : Nat) ≠ 1) h21

/-!
**Exercise 32.5 · Refuting the optimization without replaying.** Use only the exchange criterion and the previous counterexample to show that the opposite compatibility condition fails. Why does this already refute any proposed proof of universal collapse for late followed by early?

**Solution.** Opposite compatibility would give the inclusion of the good order in the bad order for every input. Apply it at the singleton zero to the proof of membership of two. This contradicts the other half of the counterexample. Universal collapse for the bad order would give exactly the same inclusion by Theorem 31.3.
-/

theorem apiNoReverse : ¬ apiRespects apiEarly apiLate := by
  intro h
  have exchange := (apiExchangeIff _ _).mp h
  exact apiBadOrder.2 (exchange (apiOne 0) 2 apiBadOrder.1)

/-!
The counterexample and the positive theorem have different scopes. A one point computation rules out a general law in one direction. The argument for the valid order covers any subset of the natural numbers, even if the set contains infinitely many values unrelated to the two rules. Keeping that quantifier in the test suite matters when future clients use a larger universe of facts.
-/

/-!
# 33. A client on the quotient

Return to the problem of merging presentations. A client processes a stream of files by merging their theories. It may split the stream at any point, give the two pieces to independent workers and combine their results. A duplicated entry should have no effect. For such a client we want a binary operation on theories with associativity, commutativity and idempotence. A caller using these laws should never need to mention representatives.

One implementation would lift a binary operation through two quotient eliminations. A second is to normalize both arguments, perform the operation on ordinary sets and package the result. The normal form is available by Chapter 29. We can even omit the last closure when packaging, since the class constructor identifies presentations with equal closures. Let us take this second route. The key calculation will compare it to taking the class of a union of arbitrary representatives.

## Choosing where to normalize
-/

def apiCombine (C : apiClosure X) (p q : apiTheory C) :=
  apiClass C (apiEither (apiNormal C p) (apiNormal C q))

/-!
**Theorem 33.1 · Computation on generators.** Combining the classes of S and T yields the class of their union.

**Proof.** Pass to the equality test for classes. The left side now closes the union of the normal forms of the two classes. Compute the normal forms as closures. This gives exactly the merge of the two closures. The right side gives the merge of the original inputs. These are equal by Theorem 30.3.
-/

theorem apiCombineClass (C : apiClosure X) (S T : apiSet X) :
    apiCombine C (apiClass C S) (apiClass C T) =
      apiClass C (apiEither S T) := by
  unfold apiCombine
  rw [apiNormalClass, apiNormalClass]
  exact (apiClassEq _ _ _).mpr (apiMergeClosed C S T)

/-!
The equality in this theorem is propositional. Replacing its proof by reflexivity would require the chosen implementation to compute away every occurrence of closure. In particular a maintainer is free to replace normalization by a more efficient lift, provided the computation theorem survives. Make this theorem the entry point for proofs by representatives.

**Proposition 33.2 · Reordering files.** Combination is commutative.

**Proof.** Take representatives by quotient induction on each argument. Rewrite the two combinations as classes of unions. Interchanging the two cases in evidence of a disjunction gives inclusion of either union in the other. Extensionality and application of the class constructor finish the proof.
-/

theorem apiCombineComm (C : apiClosure X) (p q : apiTheory C) :
    apiCombine C p q = apiCombine C q p := by
  induction p using apiTheoryInd
  rename_i S
  induction q using apiTheoryInd
  rename_i T
  rw [apiCombineClass, apiCombineClass]
  apply congrArg (apiClass C)
  exact apiExt (fun _ h => Or.symm h) (fun _ h => Or.symm h)

/-!
**Proposition 33.3 · Duplicating a file.** Combining a theory with itself returns that theory.

**Proof.** Choose a representative for the proof and reduce combination to the union of that representative with itself. Either branch of disjunction proves membership in the representative. Conversely any member gives the left branch. The collections coincide and so do their classes.
-/

theorem apiCombineIdem (C : apiClosure X) (p : apiTheory C) :
    apiCombine C p p = p := by
  induction p using apiTheoryInd
  rename_i S
  rw [apiCombineClass]
  apply congrArg (apiClass C)
  exact apiExt (fun _ h => h.elim id id) (fun _ h => .inl h)

/-!
## Parenthesization and parallel work

**Theorem 33.4 · Regrouping files.** For three theories the two binary parenthesizations give equal results.

**Proof.** By three quotient inductions it suffices to use classes of S, T and U. Compute both inner combinations and both outer combinations. Membership in the resulting unions differs only by the association of two disjunctions. For instance the middle alternative has evidence right within left in the first grouping and left within right in the second. Associativity of disjunction and extensionality identify the unions. Apply the class constructor.
-/

theorem apiCombineAssoc (C : apiClosure X) (p q r : apiTheory C) :
    apiCombine C (apiCombine C p q) r =
      apiCombine C p (apiCombine C q r) := by
  induction p using apiTheoryInd
  rename_i S
  induction q using apiTheoryInd
  rename_i T
  induction r using apiTheoryInd
  rename_i U
  rw [apiCombineClass, apiCombineClass, apiCombineClass,
    apiCombineClass]
  apply congrArg (apiClass C)
  funext x
  exact propext or_assoc

/-!
**Exercise 33.5 · A duplicated boundary.** One worker processes p and q, another processes q and r. Prove that combining their results is equivalent to combining p with the result of the second worker. Use only the published combination laws.

**Solution.** Move the outer parentheses so that p is alone on the left. The remaining expression combines q with the combination of q and r. Apply associativity in reverse at that inner expression. The two copies of q now form a subexpression and idempotence reduces it to one copy. Commutativity was unnecessary because the duplicate occurs at a shared boundary.
-/

theorem apiDuplicateBoundary (C : apiClosure X)
    (p q r : apiTheory C) :
    apiCombine C (apiCombine C p q) (apiCombine C q r) =
      apiCombine C p (apiCombine C q r) := by
  rw [apiCombineAssoc, ← apiCombineAssoc C q q r, apiCombineIdem]

/-!
Read the last proof as a maintenance test. A change from quotient classes to records containing fixed collections would touch the computation theorem and the proofs by representatives. A proof of the boundary identity can be replayed as soon as the signatures of combination and the two laws have been restored. In a large development one might put this exercise in a separate module that imports the laws through a deliberately small interface.

The theorem covers a duplicate file at the indicated position. A scheduler promising invariance under every possible retry would also need an argument turning its concrete execution history into a sequence of such legal algebraic rewrites. Algebraic laws are the starting point of that argument.

# 34. Migrating a translation client

We can now attempt an end-to-end migration. Old clients represented a theory by its generators and translated a file by taking a direct image. The new service stores quotient theories and accepts merges from independent workers. Its translation should satisfy three requirements. Equivalent input files must translate to equivalent output files. Consecutive translations must agree with one translation by the composite. Translating a merge must agree with merging the two translations.

The useful surprise is that the exactness hypothesis from Chapter 27 can be dropped. The client observes equality of generated theories at the target. The extra closure taken there is precisely what allows a mere inclusion to suffice. The proof is worth isolating because adding a stronger assumption to a widely used interface would force every producer of translations to revisit its implementation.

## Descending through the quotient

**Lemma 34.1 · Translating a redundant expansion.** For a consequence preserving map f, closing the image of the source closure gives the same target result as closing the image of the original seeds.

**Proof.** Preservation puts the image of the source closure inside the target closure of the image. Substitution of derived facts puts its entire target closure there too. Conversely extensivity puts the seeds in their source closure. Apply monotonicity of direct image and then monotonicity of target closure.
-/

theorem apiImageAbsorb {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S : apiSet X) :
    D.run (apiImage f (C.run S)) = D.run (apiImage f S) := by
  exact apiExt (apiSubstitute D (h S)) (D.mono
    (apiImageMono f (C.unit S)))

/-!
**Theorem 34.2 · Well defined translation.** If f preserves consequences and S and T have equal source closures, the images of S and T have equal classes in the target.

**Proof.** Test the target classes by equality of closures. Expand the left hand expression using the previous lemma in reverse. Substitute the equality of source closures. Collapse the right hand expansion by the same lemma in its forward direction.
-/

theorem apiDescend {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S T : apiSet X)
    (e : apiRel C S T) :
    apiClass D (apiImage f S) = apiClass D (apiImage f T) := by
  apply (apiClassEq _ _ _).mpr
  change C.run S = C.run T at e
  rw [← apiImageAbsorb h S, e, apiImageAbsorb h T]

/-!
This is exactly the compatibility proof needed by Quot.lift. The public operation can infer both closures and the function from a proof of preservation. In some developments several translations share the same domain and codomain. Supplying the function explicitly at a call site can make such a proof easier to read.
-/

def apiTranslate {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) :
    apiTheory C → apiTheory D :=
  Quot.lift (fun S => apiClass D (apiImage f S)) (apiDescend h)

/-!
**Lemma 34.3 · Compatibility with the old service.** Translating the class of S returns the class of its direct image.

**Proof.** Apply the computation rule for the lift. The function supplied on representatives takes the direct image and then its class, which is exactly the desired expression.
-/

theorem apiTranslateClass {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S : apiSet X) :
    apiTranslate h (apiClass C S) = apiClass D (apiImage f S) := by
  rfl

/-!
**Theorem 34.4 · Consecutive migrations.** Translating a theory by f and then by g agrees with translating by their composite, using the preservation proof from Proposition 26.3.

**Proof.** By quotient induction use a class represented by S. The left side reduces to the class of two successive images. The right side reduces to the class of the composite image. The direct image composition theorem identifies the representatives and hence the classes.
-/

theorem apiTranslateComp {C : apiClosure X} {D : apiClosure Y}
    {E : apiClosure Z} {f : X → Y} {g : Y → Z}
    (h : apiPreserves C D f) (k : apiPreserves D E g)
    (p : apiTheory C) :
    apiTranslate k (apiTranslate h p) =
      apiTranslate (apiPipeline h k) p := by
  induction p using apiTheoryInd
  rename_i S
  rw [apiTranslateClass, apiTranslateClass, apiTranslateClass,
    apiImageComp]

/-!
## The final acceptance test

**Exercise 34.5 · Distributing an image.** Show that a direct image of a binary union is the union of the two direct images. Does the result require either closure operation?

**Solution.** A witness in a union came from a specific branch. Keep the witness and the translation equality, and use the branch to decide which image contains the output. In reverse take the witness from the specified image and insert its membership into the appropriate side of the union. This argument knows only about predicates and functions.
-/

theorem apiImageEither (f : X → Y) (S T : apiSet X) :
    apiImage f (apiEither S T) =
      apiEither (apiImage f S) (apiImage f T) := by
  apply apiExt
  · rintro y ⟨x, hx | hx, e⟩
    · exact .inl ⟨x, hx, e⟩
    · exact .inr ⟨x, hx, e⟩
  · rintro y (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · exact ⟨x, .inl hx, e⟩
    · exact ⟨x, .inr hx, e⟩

/-!
**Theorem 34.6 · Migration across a merge.** Translating a combined theory gives precisely the combination of the translated theories.

**Proof.** Induct on both quotient inputs. On the left first compute combination on the representatives and then translation on the resulting class. On the right compute both translations before computing combination. The equality remaining under the class constructor is distribution of direct image over union, proved in the exercise.
-/

theorem apiMigrateMerge {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (p q : apiTheory C) :
    apiTranslate h (apiCombine C p q) =
      apiCombine D (apiTranslate h p) (apiTranslate h q) := by
  induction p using apiTheoryInd
  rename_i S
  induction q using apiTheoryInd
  rename_i T
  rw [apiCombineClass, apiTranslateClass, apiTranslateClass,
    apiTranslateClass, apiCombineClass, apiImageEither]

/-!
Review the assumptions that reached the last line of this project. The signature contains closures, a map, preservation and the two input theories. It contains no operation on generators, finiteness premise, enumeration algorithm, section of the map or global choice of representatives. The concrete producers from Chapter 26 can still use the result. Their operation equations have already been converted to preservation.

There is a practical way to organize such a migration in a live library. Publish the comparison lemmas while the old definitions are still available. Convert one downstream proof using only those lemmas. Try changing a representation locally and observe which arguments need repair. Only then consider a mass replacement of names. The boundary identity and the translation theorem above give two clients with different dependencies for that experiment. A successful migration preserves what each client can actually observe.
-/

end

/-!
# 35. An alphabet for a thousand proofs

Suppose that a geometry project composes coordinate transformations of a fixed space. Another group concatenates loops based at one vertex in a graph, and a third composes transformations of a data structure. A routine proof in all three groups moves parentheses and removes identity maps. After a refactor the parentheses move again. A sequence of instructions to rewrite particular subterms has to be repaired wherever the old shapes have disappeared.

What should the teams share? Even the answer "a tactic for associativity" leaves open the crucial question of what the tactic promises. We will specify a language of requests, give it a semantics and prove a theorem about every request in that language. This changes the economics of automation. A new client will have to connect its goal to the language, but can use the full correctness argument for free.

## The requests

Take a countable alphabet of slots numbered from zero. An expression is either a unit symbol, a slot, or the product of two expressions in a specified order. For now even a product of two units is a different tree from a single unit. Let an algebra consist of a carrier A, a unit e, an operation m, the two identity laws and associativity. Such an algebra is called a monoid. An assignment v supplies an element of A for each slot. Interpret a tree recursively, reading each symbol in this algebra.
-/

section

inductive CertTree where
  | one
  | slot (i : Nat)
  | pair (l r : CertTree)
  deriving DecidableEq, Repr

structure CertAlg (A : Type) where
  e : A
  m : A → A → A
  lid : ∀ a, m e a = a
  rid : ∀ a, m a e = a
  assoc : ∀ a b c, m (m a b) c = m a (m b c)

variable {A B : Type}

def certVal (M : CertAlg A) (v : Nat → A) : CertTree → A
  | .one => M.e
  | .slot i => v i
  | .pair l r => M.m (certVal M v l) (certVal M v r)

/-!
**Example 35.1 · A first request.** In every algebra and assignment the product of the unit and slot seven has the same value as slot seven.

**Proof.** Unfold evaluation at the product and both leaves. Its value is the operation on e and v seven. The left identity law at v seven yields the required equality. The last line below relies on Lean reducing these particular evaluations during type comparison.
-/

theorem certSeven (M : CertAlg A) (v : Nat → A) :
    certVal M v (.pair .one (.slot 7)) = certVal M v (.slot 7) := by
  exact M.lid (v 7)

/-!
**Proposition 35.2 · Preserving grouping.** If two assignments give equal values at every slot then their interpretations agree on every tree, for the same algebra.

**Proof.** Induct on the tree. A unit ignores the assignment. At a slot use the given equality. At a product the two induction hypotheses identify the arguments of the same operation, so congruence gives the result. The proof never calls an algebra law. This observation will matter if we extend the syntax by an operation whose laws are unknown.
-/

theorem certAssign (M : CertAlg A) (v w : Nat → A)
    (h : ∀ i, v i = w i) (t : CertTree) :
    certVal M v t = certVal M w t := by
  induction t with
  | one => rfl
  | slot i => exact h i
  | pair l r a b =>
    change M.m (certVal M v l) (certVal M v r) = _
    rw [a, b]
    rfl

/-!
## Reading the contract

We call two trees universally equal if their interpretations agree for all small carriers, all such algebras and all assignments. Here small means belonging to Lean's first type universe. This choice includes the list model we need. Distinct slot numbers need never be interpreted by distinct values. With one slot for each repeated subexpression the tree can express useful coincidences in a goal.
-/

def certEq (s t : CertTree) : Prop :=
  ∀ {X : Type} (M : CertAlg X) (v : Nat → X),
    certVal M v s = certVal M v t

/-!
**Proposition 35.3 · The two sides of identity.** For each tree t the products of t with the unit on opposite sides are universally equal.

**Proof.** Fix a model. The left identity law collapses the first product and the right identity law collapses the second to the same value. Compose the first equality with the reverse of the second.
-/

theorem certBoth (t : CertTree) :
    certEq (.pair .one t) (.pair t .one) := by
  intro X M v
  exact (M.lid (certVal M v t)).trans (M.rid _).symm

/-!
**Exercise 35.4 · A parser test.** Can a checker decide universal equality by comparing the two expression trees for literal identity? Exhibit a universally equal pair that fails this test.

**Solution.** Use a product of two units and a single unit. In every interpretation left identity identifies their values. At the level of syntax the outer constructors differ, so the pair cannot pass a test for equality of trees. This test could still serve as an inexpensive first attempt.
-/

theorem certParse :
    certEq (.pair .one .one) .one ∧
    CertTree.pair .one .one ≠ .one := by
  constructor
  · intro X M v
    exact M.lid M.e
  · decide

/-!
# 36. A normal form with a meaning

In a hand proof of a long product identity, one often puts a finger on the first interesting factor on the left and searches for the corresponding factor on the right. Continue from there. What survives the removal of all parentheses is a word, a finite list of slot numbers with order and multiplicity intact. We call this list the frontier of the tree. Units contribute no letters. At a product we concatenate the frontiers, left before right.

The frontier is data that we can compare. It also needs a semantics. Interpret a word by starting with the unit at the right end and folding each successive letter onto the front of the result, using the operation in the target algebra. We must relate this particular choice of parentheses to the arbitrary parentheses in the input.
-/

def certWord : CertTree → List Nat
  | .one => []
  | .slot i => [i]
  | .pair l r => certWord l ++ certWord r

def certRead (M : CertAlg A) (v : Nat → A) : List Nat → A
  | [] => M.e
  | i :: w => M.m (v i) (certRead M v w)

/-!
**Example 36.1 · The repeated factor.** The product of slots two and five followed by the product of the unit with slot two has frontier two, five, two.

**Proof.** The first subtree produces the concatenation of two singleton lists. The second contributes an empty list followed by a singleton. Concatenate these results. Keeping the last two is essential for operations such as iteration of a function where a second occurrence may change the value.
-/

theorem certRepeated :
    certWord (.pair (.pair (.slot 2) (.slot 5))
      (.pair .one (.slot 2))) = [2, 5, 2] := by
  rfl

/-!
## Finding the intermediate lemma

Try the structural induction on the input before writing any helper. In the product case the induction hypotheses describe the values of two separate words. The target describes a single word formed by appending one to the other. We want an algebraic interface for that list operation. Generalize the two words to arbitrary lists. This avoids a simultaneous induction on syntax and its image.

**Lemma 36.2 · Reading past a seam.** Reading the concatenation of any two words gives the product of their separate readings.

**Proof.** Induct on the first word. With an empty first word concatenation leaves the second word unchanged, and the proposed product collapses by left identity. With a leading letter i, remove it and apply the induction hypothesis to the tail and second word. This gives v i multiplied by a product. Associate to the left, joining v i to the reading of the tail. That factor is precisely the reading of the original first word.
-/

theorem certSeam (M : CertAlg A) (v : Nat → A)
    (u w : List Nat) :
    certRead M v (u ++ w) =
      M.m (certRead M v u) (certRead M v w) := by
  induction u with
  | nil => exact (M.lid _).symm
  | cons i t ih =>
    change M.m (v i) (certRead M v (t ++ w)) = _
    rw [ih]
    exact (M.assoc _ _ _).symm

/-!
**Theorem 36.3 · Interpretation after normalization.** Reading the frontier of any tree gives its original value in every algebra.

**Proof.** Induct on the tree. Both interpretations give the unit at a unit leaf. At a slot i the singleton word reads as v i times the unit, so use right identity. At a product split the reading along the seam between the two frontiers. Substitute the two induction hypotheses to obtain exactly the recursive definition of evaluation.
-/

theorem certMeaning (M : CertAlg A) (v : Nat → A)
    (t : CertTree) :
    certRead M v (certWord t) = certVal M v t := by
  induction t with
  | one => rfl
  | slot i => exact M.rid (v i)
  | pair l r a b =>
    rw [certWord, certSeam, a, b]
    rfl

/-!
Read the three uses of algebra laws in reverse. The arbitrary bracketing at an internal node costs associativity. The empty prefix in the seam lemma costs left identity. The otherwise harmless final unit in a singleton costs right identity. A development for nonempty products in a semigroup would need a different base case and a different representation of words.

**Exercise 36.4 · A meeting point.** Give a proof of universal equality from equality of frontiers without making any further structural inductions.

**Solution.** Choose the target algebra and assignment. Apply the word reader to the frontier equality by congruence. Replace the reading of each frontier with the evaluation of its tree, using the theorem in this chapter twice. This method leaves room for replacing the algorithm that establishes the middle equality.
-/

theorem certReflect {s t : CertTree} (h : certWord s = certWord t) :
    certEq s t := by
  intro X M v
  have step := congrArg (certRead M v) h
  rw [certMeaning, certMeaning] at step
  exact step

/-!
## Debugging by intermediate types

A useful practice in a team review is to read just the types of the three equalities used in certReflect. Before rewriting, step compares two elements of the target algebra. Its arguments are readings, so the theorem about interpretation fires on both sides. If the expression had instead been left as an equality of words, there would be no occurrence of a reading to rewrite. In that situation exposing more definitions of evaluation usually makes matters worse. The operation to apply is congruence with the word reader.

The proof of certReflect contains no path to a particular subtree. A client with concrete syntax can supply the middle equality by reduction and reflexivity. This technique of replacing a goal by computation on syntax backed by a correctness theorem is a form of proof by reflection.
-/

/-!
# 37. A model that hears every letter

Suppose two frontiers differ. Has the algorithm failed to prove a genuine identity? This question separates a useful sufficient test from a decision procedure. A countermodel for just one failed equation would settle that equation. We want a single model in which every pair of distinct frontiers can be distinguished.

Numbers under addition will miss a change of order. Boolean disjunction will also miss a change of multiplicity. Instead store the entire sequence of events in the carrier. The algebra consists of lists of natural numbers under concatenation with empty list as unit. Assign to each slot a singleton list bearing its own number. This is an example of the free monoid construction, in which the generators remain visible in their products.
-/

def certLetters : CertAlg (List Nat) where
  e := []
  m := List.append
  lid := List.nil_append
  rid := List.append_nil
  assoc := List.append_assoc

def certLetter (i : Nat) : List Nat := [i]

/-!
**Lemma 37.1 · The recording assignment.** Evaluation in the list algebra at the singleton assignment returns the frontier.

**Proof.** Induct on the tree. By construction the unit yields an empty word and a slot yields the corresponding singleton. At a product the operation concatenates the evaluation results. Substituting the induction hypotheses gives exactly the recursive clause for the frontier.
-/

theorem certRecord (t : CertTree) :
    certVal certLetters certLetter t = certWord t := by
  induction t with
  | one => rfl
  | slot i => rfl
  | pair l r a b =>
    rw [certVal, a, b]
    rfl

/-!
**Theorem 37.2 · Completeness of the frontier.** Two trees are universally equal if and only if they have identical frontiers.

**Proof.** Apply universal equality to the recording assignment. The lemma identifies each evaluation with the corresponding frontier, proving necessity. Sufficiency follows by reading the common frontier in each model, as established at the end of Chapter 36.
-/

theorem certComplete (s t : CertTree) :
    certEq s t ↔ certWord s = certWord t := by
  constructor
  · intro h
    simpa only [certRecord] using h certLetters certLetter
  · exact certReflect

/-!
## Giving failure a type

The semantic definition quantifies over all small carriers. A direct attempt to enumerate them would be pointless. Instead decide equality of finite lists, then use the equivalence to give a specification for both outcomes. We return a Boolean to expose an elementary interface for callers that also have their own error reporting.
-/

def certTest (s t : CertTree) : Bool :=
  decide (certWord s = certWord t)

/-!
**Corollary 37.3 · The success specification.** The test returns true exactly for universally equal inputs.

**Proof.** The decision procedure for list equality returns true exactly when its inputs are equal. Here these inputs are the frontiers. Use the preceding equivalence in reverse.
-/

theorem certTestLaw (s t : CertTree) :
    certTest s t = true ↔ certEq s t := by
  rw [certComplete]
  exact decide_eq_true_iff

/-!
**Corollary 37.4 · The failure witness.** If the test returns false then evaluating the inputs in the recording assignment gives different results.

**Proof.** Assume the evaluations coincide. Convert the equality into one of frontiers. By completeness and the success specification the test then returns true, contradicting the observed result. The carrier, operation and assignment used in the conclusion are available even to a caller that knows nothing about the proof.
-/

theorem certFailure (s t : CertTree) (h : certTest s t = false) :
    certVal certLetters certLetter s ≠
      certVal certLetters certLetter t := by
  intro e
  rw [certRecord, certRecord] at e
  have y := (certTestLaw s t).2 (certReflect e)
  rw [h] at y
  cases y

/-!
**Exercise 37.5 · A misleading rejection.** Give two trees rejected as a pair by the test although they have identical values in every algebra under any constant assignment.

**Solution.** Take distinct slot leaves, say zero and one. Their frontiers are unequal singletons. Under any constant assignment both evaluations are the chosen constant. Consequently a rejection alone must never be reported as a disproof of a concrete client goal. One must check the quantifiers of that goal.
-/

theorem certConstant :
    certTest (.slot 0) (.slot 1) = false ∧
    ∀ (M : CertAlg A) (a : A),
      certVal M (fun _ => a) (.slot 0) =
      certVal M (fun _ => a) (.slot 1) := by
  exact ⟨rfl, fun _ _ => rfl⟩

/-!
In a batch job, preserve the two frontiers on failure. They supply an explanation without storing a second copy of any algebra. A discrepancy in slot numbers can indicate a mistaken identity, an inconsistent numbering convention, or a genuine law particular to the target. We will see all three possibilities.
-/

/-!
# 38. Connecting a goal to its syntax

A team maintaining a simplifier for state transformations sends a concrete goal. In execution order the three operations are f, g and f again. One side contains a redundant identity map, and the two sides have different grouping. Our test accepts two trees. What prevents a buggy translator from handing it the same tree twice, regardless of the original equation?

**Figure 38 · The reification obligation.** The left and right terms must be connected to evaluations of the actual syntax trees before equality of those evaluations proves the desired goal.

The missing step is called reification. We must turn expressions into data and justify that the data denote exactly the expressions in the goal. One can discharge this step by definitional equality when evaluation computes the requested expression. More general translations supply explicit equalities. We start with the general rule so that it is clear who is responsible for what.

**Theorem 38.1 · A client contract.** Let x and y belong to the same algebra. Choose two trees s and t, and one assignment v. Given that x is the value of s, y is the value of t, and the test succeeds on s and t, then x equals y.

**Proof.** Convert success to universal equality. Specialize to the chosen algebra and assignment. Place the first reification equality before this step and the reverse of the second equality after it. Every middle endpoint now matches.
-/

theorem certClient (M : CertAlg A) (v : Nat → A)
    (s t : CertTree) (x y : A)
    (l : x = certVal M v s) (r : y = certVal M v t)
    (ok : certTest s t = true) : x = y := by
  have h : certEq s t := (certTestLaw s t).1 ok
  exact l.trans ((h M v).trans r.symm)

/-!
## A transformation library

For transformations of A we choose execution order as the algebra operation. Thus m f g runs f first, followed by g. The operation is associative because both composites applied to an argument a compute the third function at the second function at the first function at a. The identity map on either side leaves the other function unchanged. All three laws here hold by reduction. Use slot zero for f and all remaining slots for g. Multiple names for g could cost completeness at a particular goal, as Exercise 37.5 warns.
-/

def certRun (A : Type) : CertAlg (A → A) where
  e := id
  m f g := g ∘ f
  lid _ := rfl
  rid _ := rfl
  assoc _ _ _ := rfl

def certEnv (f g : A → A) : Nat → (A → A)
  | 0 => f
  | _ + 1 => g

def certLeft : CertTree :=
  .pair (.pair (.slot 0) .one) (.pair (.slot 1) (.slot 0))

def certRight : CertTree :=
  .pair (.pair (.slot 0) (.slot 1)) (.slot 0)

/-!
**Example 38.2 · One call to the checker.** For any two transformations f and g, composing the execution of f and the identity with the execution of g then f gives the same map as executing the grouped pair f then g followed by f.

**Proof.** The left tree evaluates to f after g after the identity after f. The right tree evaluates to f after g after f. Their frontiers are both zero, one, zero. All three premises of the client contract therefore hold by computation.
-/

theorem certCall (f g : A → A) :
    (f ∘ g) ∘ (id ∘ f) = f ∘ (g ∘ f) := by
  exact certClient (certRun A) (certEnv f g)
    certLeft certRight _ _ rfl rfl rfl

/-!
For these particular operations the original equation also follows by reduction. Its purpose is to make the interface visible. For an operation supplied abstractly, reducing the two interpretations still checks the translation, while the change of parentheses may require a genuine law.

**Example 38.3 · Abstract multiplication.** For arbitrary elements a, b and c of any algebra, the product of a times the unit with b times c equals the product of a times b with c.

**Proof.** Choose slots zero through two for a, b and c. Both frontiers are zero, one, two. Each evaluation computes to the indicated parenthesized expression, so the client contract applies. The abstraction over M prevents the checker from reducing away the algebraic laws by inspecting their implementation.
-/

theorem certAbstract (M : CertAlg A) (a b c : A) :
    M.m (M.m a M.e) (M.m b c) = M.m (M.m a b) c := by
  let v : Nat → A := fun i =>
    if i = 0 then a else if i = 1 then b else c
  exact certClient M v
    (.pair (.pair (.slot 0) .one) (.pair (.slot 1) (.slot 2)))
    (.pair (.pair (.slot 0) (.slot 1)) (.slot 2))
    _ _ rfl rfl rfl

/-!
**Exercise 38.4 · Two symbol tables.** Show that allowing unrelated assignments on the two sides invalidates the client contract even when the trees are identical.

**Solution.** Use the list algebra and slot zero twice. Let the first assignment return an empty list everywhere and the second return a singleton everywhere. The test succeeds since it sees the same tree, yet evaluation distinguishes the two lengths. A translator must arrange for a common table or prove agreement on the relevant slots.
-/

theorem certTables :
    certTest (.slot 0) (.slot 0) = true ∧
    certVal certLetters (fun _ => []) (.slot 0) ≠
      certVal certLetters (fun _ => [1]) (.slot 0) := by
  exact ⟨rfl, by decide⟩

/-!
# 39. Making room for the tail

A long left-associated input exposes a weakness of our reference normalizer. Every time we attach a new letter on the right, concatenation revisits the entire old prefix. The verification team wants a faster implementation and the applications team wants to keep certClient unchanged. This is precisely the situation in which a simple specification repays its cost.

Imagine that the caller has already built the word for everything to the right of a tree. Put that word in an argument called tail. A unit returns the tail unchanged. A slot places a single letter at the front. At a product process the right subtree first and pass its result to the left subtree. The traversal order is reversed, yet each cons places its letter at the front of the result.
-/

def certEmit : CertTree → List Nat → List Nat
  | .one, tail => tail
  | .slot i, tail => i :: tail
  | .pair l r, tail => certEmit l (certEmit r tail)

/-!
**Example 39.1 · The waiting suffix.** Emitting the product of slots four and nine with the suffix nine, six produces four, nine, nine, six.

**Proof.** The right child puts nine on the front of the two supplied letters. The left child puts four on that result. Even equal letters on opposite sides of the seam remain distinct occurrences.
-/

theorem certWaiting :
    certEmit (.pair (.slot 4) (.slot 9)) [9, 6] = [4, 9, 9, 6] := by
  rfl

/-!
## Choosing an induction hypothesis

The eventual caller cares about an empty tail. Proving that special case by immediate induction leaves a hole. At a product, the recursive call for the left child is made on a tail that already contains the entire right child. The induction hypothesis about an empty tail says nothing about this call. Quantify over the tail after choosing the tree for induction.

**Theorem 39.2 · The accumulator invariant.** For every tree and every supplied tail, emission equals concatenation of the tree's frontier with that tail.

**Proof.** Induct on the tree with the tail free. For a unit, concatenating an empty list returns the tail. For a slot, concatenating a singleton returns its letter consed onto the tail. For a product apply the induction hypothesis for the left child to the result of emitting the right child. Apply the other induction hypothesis to this inner emission with the original tail. Reassociate the two concatenations so the child frontiers are combined before appending the tail.
-/

theorem certSuffix (t : CertTree) (tail : List Nat) :
    certEmit t tail = certWord t ++ tail := by
  induction t generalizing tail with
  | one => rfl
  | slot i => rfl
  | pair l r a b =>
    rw [certEmit, a, b, certWord, List.append_assoc]

/-!
**Corollary 39.3 · An empty suffix.** Emission starting with an empty tail agrees with the reference normalizer on every tree.

**Proof.** Apply the invariant to the empty list. The right identity law of list concatenation removes that list.
-/

theorem certEntry (t : CertTree) :
    certEmit t [] = certWord t := by
  rw [certSuffix, List.append_nil]

/-!
## Trading implementations

Keep the definition of the original test. Call the new implementation directly when an application computes a result. Then convert the proof of success across the interface theorem below. This lets old scripts use the previous reduction behavior, even if the replacement computes in a very different order.
-/

def certQuick (s t : CertTree) : Bool :=
  decide (certEmit s [] = certEmit t [])

/-!
**Proposition 39.4 · A change on both branches.** The new test agrees with the old test as a Boolean function on pairs of trees, including failures.

**Proof.** Use function extensionality twice to supply the input trees. Replace both emissions by their frontiers. The remaining decision procedures compute on identical data.
-/

theorem certSameTest : certQuick = certTest := by
  funext s t
  unfold certQuick certTest
  rw [certEntry, certEntry]

/-!
**Exercise 39.5 · Composing builders.** A builder is a function from tail words to words. Show that as a function, the builder of a product is the composition of the left builder after the right builder. Then show that building the unit acts as the identity on words. Explain why no list associativity lemma is required for these two statements.

**Solution.** Apply both sides of each proposed function equality to an arbitrary tail. For a product the recursive call on the right makes exactly the input to the call on the left. For the unit the recursive clause returns the input. These equations concern only the implementation. Associativity entered when relating the implementation to the frontier.
-/

theorem certBuilder (l r : CertTree) :
    certEmit (.pair l r) = certEmit l ∘ certEmit r ∧
    certEmit .one = id := by
  exact ⟨by funext w; rfl, by funext w; rfl⟩

/-!
The name certQuick records a design aim. So far the proofs establish equality of results. To say more about performance we need a cost model and a family of inputs. In particular, recursion on a tree with two recursive calls need not use constant stack space.
-/

/-!
# 40. Counting work on a bad family

Ask an optimizer for a witness that the old algorithm is expensive. A single long expression might be slow for unrelated reasons. Instead construct a family indexed by n, keep the operation of interest fixed, and prove the exact count for every member of the family. This gives a test case that can grow with the library.

We use an abstract implementation in which list concatenation copies all cells in the left argument and shares the right argument. Charge one unit per new list cell. A singleton takes one cell, the empty word costs nothing, and inspecting a node of the tree carries no charge. In the version using a tail, cons costs one cell. The size function below counts the cells of a finished frontier. The cost definitions are mathematical recurrences. Evaluating these definitions themselves as programs would incur other costs.
-/

def certCells (t : CertTree) := (certWord t).length

def certSlowCost : CertTree → Nat
  | .one => 0
  | .slot _ => 1
  | .pair l r => certSlowCost l + certSlowCost r + certCells l

def certFastCost : CertTree → Nat
  | .one => 0
  | .slot _ => 1
  | .pair l r => certFastCost l + certFastCost r

def certComb : Nat → CertTree
  | 0 => .one
  | n + 1 => .pair (certComb n) (.slot n)

/-!
**Lemma 40.1 · Exactly the output.** For every tree the emission charge equals the length of its frontier.

**Proof.** Induct on the input. Each leaf has exactly the charge of its own frontier. In the product case, length of concatenation is the sum of the two lengths. Each equals the charge of its corresponding child. This is the defining sum for the product.
-/

theorem certTight (t : CertTree) :
    certFastCost t = certCells t := by
  induction t with
  | one => rfl
  | slot i => rfl
  | pair l r a b =>
    rw [certFastCost, a, b]
    unfold certCells
    rw [certWord, List.length_append]

/-!
**Lemma 40.2 · Length of the comb.** Start with a unit and attach one slot at a time on the right of the entire previous tree. After n steps the charge for emission and the length of the frontier both equal n.

**Proof.** By the previous lemma it suffices to compute the charge. Initially it is zero. Each new outer product adds exactly the charge of one slot. Induction gives the result.
-/

theorem certLength (n : Nat) :
    certFastCost (certComb n) = n ∧ certCells (certComb n) = n := by
  have h : certFastCost (certComb n) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [certComb, certFastCost, ih]
      rfl
  exact ⟨h, (certTight _).symm.trans h⟩

/-!
## Summing without division

**Theorem 40.3 · Allocation on the comb.** Twice the reference charge on the n-step comb equals n times its successor.

**Proof.** At zero both counts vanish. Extending the comb adds one singleton cell and n copied cells by the length lemma. Double this increment and add the induction value n times its successor. Factoring out the common successor gives the successor times the quantity n plus two. The formal calculation instead expands the desired product with the successor law for multiplication and uses additive arithmetic for the rest.
-/

theorem certQuadratic (n : Nat) :
    2 * certSlowCost (certComb n) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [certComb, certSlowCost, certSlowCost, (certLength n).2]
    rw [Nat.succ_mul n (n + 2), Nat.mul_succ n (n + 1)]
    omega

/-!
For a regression suite this family has a useful independent parameter. Replacing every slot number by zero would still stress repeated copying. A suite that varied only the number of distinct symbols could miss the same issue in a heavily repeated product.

-/

def certOtherComb : Nat → CertTree
  | 0 => .one
  | n + 1 => .pair (.slot n) (certOtherComb n)

/-!
**Exercise 40.4 · The opposite comb.** Start with a unit and attach each new slot on the left of the entire previous tree. Determine the exact reference charge after n steps, including the first product with a unit on the right.

**Solution.** Each step makes a singleton and copies it into the concatenation. The long right argument is shared. Thus every step adds two cells, even if the right argument is empty in this model. Starting with zero cells gives twice n. Prove this by induction using the known constant size of the singleton.
-/

theorem certOtherCharge (n : Nat) :
    certSlowCost (certOtherComb n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [certOtherComb, certSlowCost, ih]
    change 1 + 2 * n + 1 = _
    omega

/-!
The equations do not predict a wall-clock ratio. They ignore the cost of traversing units, comparing words, translating terms, elaborating proofs, memory reuse and checking by the kernel. A benchmark should keep these phases separate so that a change in one does not mask a regression in another.
-/

/-!
# 41. Instantiating a verified pattern

A client normalizes a large expression whose outer shape coincides with yesterday's goal. Only the factors have changed. If the proof was universal, each old slot should be allowed to stand for an entire new expression. That observation lets a library store small general patterns and instantiate them at scale.

A substitution σ supplies a replacement tree for each slot. It acts simultaneously. When we reach slot i, we return σ i as given. We never reapply σ to its own output in this operation. Otherwise even a map sending slot zero to itself could prevent the program from finishing.
-/

def certSub (σ : Nat → CertTree) : CertTree → CertTree
  | .one => .one
  | .slot i => σ i
  | .pair l r => .pair (certSub σ l) (certSub σ r)

/-!
**Lemma 41.1 · Two levels of assignment.** Evaluating a substituted tree at v gives the value of the old tree at the assignment that sends i to the value of σ i at v.

**Proof.** Induct on the original tree. The two readings of the unit coincide. For a slot, one side evaluates its replacement and the other looks up precisely that evaluation. At a product, apply the two induction hypotheses and keep the algebra operation fixed. Function composition in the formula builds the new assignment.
-/

theorem certSubVal (M : CertAlg A) (v : Nat → A)
    (σ : Nat → CertTree) (t : CertTree) :
    certVal M v (certSub σ t) =
      certVal M (certVal M v ∘ σ) t := by
  induction t with
  | one => rfl
  | slot i => rfl
  | pair l r a b =>
    rw [certSub, certVal, a, b]
    rfl

/-!
**Theorem 41.2 · Reusing a certificate.** A successful test remains successful after applying any one simultaneous substitution to both inputs.

**Proof.** Translate success to universal equality. Fix an algebra and an assignment for the new trees. Evaluate every replacement to get a single assignment for the old trees. The old universal equality applies at that assignment. The substitution lemma identifies its endpoints with the new evaluations. Translate back to test success. This last step is exactly where completeness earns its keep.
-/

theorem certInstance (σ : Nat → CertTree) (s t : CertTree)
    (ok : certTest s t = true) :
    certTest (certSub σ s) (certSub σ t) = true := by
  apply (certTestLaw _ _).2
  intro X M v
  rw [certSubVal, certSubVal]
  exact (certTestLaw _ _).1 ok M (certVal M v ∘ σ)

/-!
## Building a library of patterns

An interface for sharing should specify what happens when one client instantiates a pattern and another client instantiates the result. An equality of syntax is stronger here than agreement of interpretations. For example, it can let an implementation compare two serialized requests before even picking an algebra.

**Proposition 41.3 · Composing substitutions.** Applying σ first and τ second to a tree returns exactly the tree obtained by replacing each i once with the result of applying τ to σ i.

**Proof.** At a unit neither pass changes the tree. At a slot i the first pass leaves σ i, so the second pass is precisely the prescribed replacement. At a product apply the result to each child by structural induction. Joining the two resulting trees preserves their literal equalities.
-/

theorem certSubComp (σ τ : Nat → CertTree) (t : CertTree) :
    certSub τ (certSub σ t) =
      certSub (certSub τ ∘ σ) t := by
  induction t with
  | one => rfl
  | slot i => rfl
  | pair l r a b =>
    rw [certSub, certSub, a, b]
    rfl

/-!
**Exercise 41.4 · The danger of negative caching.** A service remembers a failed test and refuses to try any of its instances. Construct a substitution under which this policy misses a valid equation.

**Solution.** Use the distinct slot leaves from Chapter 37. Replace each by the unit. The failed comparison of two different singleton words becomes a successful comparison of two empty words. The failure witness for the original equation assigns different values to the two slots, and the new instance cannot reproduce this assignment.
-/

theorem certNegative :
    ∃ σ : Nat → CertTree,
      certTest (.slot 0) (.slot 1) = false ∧
      certTest (certSub σ (.slot 0))
        (certSub σ (.slot 1)) = true := by
  exact ⟨fun _ => .one, rfl, rfl⟩

/-!
**Exercise 41.5 · A safe exception.** Suppose a second substitution can undo the first on the two trees of interest, with literal equality of trees. Show that success on the instance implies success on the original pair.

**Solution.** Instantiate the successful comparison again using the second substitution. Replace the two doubly substituted trees by their originals with the supplied equalities. The argument only uses the two specified round trips. There is no obligation to undo the substitution everywhere.
-/

theorem certRecover (σ τ : Nat → CertTree) (s t : CertTree)
    (hs : certSub τ (certSub σ s) = s)
    (ht : certSub τ (certSub σ t) = t)
    (ok : certTest (certSub σ s) (certSub σ t) = true) :
    certTest s t = true := by
  have z := certInstance τ _ _ ok
  rw [hs, ht] at z
  exact z

/-!
# 42. A hole in a large expression

Two enormous products differ at one position. A reviewer needs to understand whether the change at that position preserves the equation. A replay of both full normalizations obscures the size of the change. Can one test just the two small subtrees?

A one-hole context is a tree with exactly one missing subtree. Construct it by starting with a hole. At each new parent, put the earlier context on one side and a fixed tree on the other. The operation of plugging a tree into the hole is recursive on this construction. Each frame stores the information needed to rebuild a parent, a design that will recur when we interpret a path supplied by a proof search procedure.
-/

inductive CertHole where
  | here
  | left (c : CertHole) (r : CertTree)
  | right (l : CertTree) (c : CertHole)

def certPlug : CertHole → CertTree → CertTree
  | .here, t => t
  | .left c r, t => .pair (certPlug c t) r
  | .right l c, t => .pair l (certPlug c t)

/-!
**Proposition 42.1 · Lifting a concrete proof.** In a fixed algebra and assignment, if s and t have equal values then plugging them into the same context gives equal values.

**Proof.** Induct on the context. A lone hole gives exactly the original equality. At a parent, apply the induction hypothesis to the side containing the hole. The opposite side contributes the same fixed value to both products. Congruence of the operation in the varying argument gives the result in either case.
-/

theorem certLift (M : CertAlg A) (v : Nat → A) (s t : CertTree)
    (h : certVal M v s = certVal M v t) (c : CertHole) :
    certVal M v (certPlug c s) = certVal M v (certPlug c t) := by
  induction c with
  | here => exact h
  | left c r ih =>
    exact congrArg (fun x => M.m x (certVal M v r)) ih
  | right l c ih =>
    exact congrArg (M.m (certVal M v l)) ih

/-!
## Recovering local information

For a converse we need to eliminate the common material around the hole. In an arbitrary monoid a factor might erase all information to one side. The recording model has a special property. Lists with the same prefix are equal exactly when their tails agree. The analogous statement for a common suffix follows by reversing both lists. These two cancellation laws supply a stronger result at the universal level.

**Lemma 42.2 · Extracting the inner word.** If plugging s and t into the same context gives equal frontiers, the two inner frontiers agree.

**Proof.** Induct on the context, keeping the equality of the outer words as a premise. At a lone hole that premise suffices. If the hole is on the left, cancel the common right frontier from the two concatenations. If it is on the right, cancel the common left frontier. In either case we now have the premise for the smaller context.
-/

theorem certExtract (s t : CertTree) (c : CertHole)
    (h : certWord (certPlug c s) = certWord (certPlug c t)) :
    certWord s = certWord t := by
  induction c with
  | here => exact h
  | left c r ih =>
    apply ih
    simp only [certPlug, certWord] at h
    exact List.append_cancel_right h
  | right l c ih =>
    apply ih
    simp only [certPlug, certWord] at h
    exact List.append_cancel_left h

/-!
**Theorem 42.3 · A local decision.** A pair of trees related by a common one-hole context passes the universal test exactly when the two fillings do.

**Proof.** For necessity, turn success into equality of outer frontiers. Extract the inner equality and reflect it to get inner success. For sufficiency, interpret inner success in an arbitrary model, lift the equality through the context, and invoke completeness of the test.
-/

theorem certLocal (c : CertHole) (s t : CertTree) :
    certTest (certPlug c s) (certPlug c t) = true ↔
      certTest s t = true := by
  rw [certTestLaw, certTestLaw]
  constructor
  · intro h
    exact certReflect (certExtract s t c ((certComplete _ _).1 h))
  · intro h X M v
    exact certLift M v s t (h M v) c

/-!
**Exercise 42.4 · An erasing factor.** In the transformation model on natural numbers exhibit two different transformations that become equal when followed by the same third transformation. Explain why this does not invalidate the local decision theorem.

**Solution.** Take the identity and successor, which disagree at zero. Follow each by the map constantly zero. Both composite maps return zero for every input. This example only establishes equality in one model. A universally valid equality would have to hold as well under the recording assignment, where the common factor can be canceled.
-/

theorem certErase :
    ∃ f g h : Nat → Nat,
      f ≠ g ∧ (certRun Nat).m f h = (certRun Nat).m g h := by
  refine ⟨id, Nat.succ, fun _ => 0, ?_, rfl⟩
  intro eq
  have bad : 0 = 1 := congrFun eq 0
  cases bad

/-!
In an implementation the caller still has to justify the common context. Reusing a result for a changed surrounding tree simply because the same numerical path led to the edit would omit this premise.
-/

/-!
# 43. An explicit calculus of rewrites

The frontier test tells a reviewer that two trees agree. In a difficult port the reviewer might also want a derivation from a small set of equations with identifiable intermediate trees. Such derivations can be translated between libraries even if the libraries use different normalizers.

We give our calculus seven rules. Reflexivity, symmetry and transitivity describe an equivalence relation. Congruence lets us join two pairs of related trees. The last three rules are the two identity laws and associativity. The relation is inductive, so every derivation is assembled from these rules in finitely many steps. The indices of a derivation are its initial and final trees. In particular the middle tree in a transitivity step has to match on both sides.
-/

inductive CertDer : CertTree → CertTree → Prop where
  | same (t) : CertDer t t
  | back {s t} : CertDer s t → CertDer t s
  | chain {s t u} : CertDer s t → CertDer t u → CertDer s u
  | join {s t p q} : CertDer s t → CertDer p q →
      CertDer (.pair s p) (.pair t q)
  | left (t) : CertDer (.pair .one t) t
  | right (t) : CertDer (.pair t .one) t
  | turn (a b c) :
      CertDer (.pair (.pair a b) c) (.pair a (.pair b c))

/-!
**Example 43.1 · A zigzag.** Derive the equation between a product with a left unit and the corresponding product with a right unit.

**Proof.** Remove the left unit to reach the shared tree. Traverse the right identity rule backwards to insert a unit on the right. Transitivity connects the two steps. The result is the syntactic counterpart of Proposition 35.3.
-/

theorem certZigzag (t : CertTree) :
    CertDer (.pair .one t) (.pair t .one) := by
  exact .chain (.left t) (.back (.right t))

/-!
**Theorem 43.2 · Soundness of derivations.** Every derivable equation holds universally.

**Proof.** Fix an algebra and assignment. Induct on the derivation. Interpret reflexivity, reversal and chaining by reflexivity, symmetry and transitivity of equality. Congruence follows by applying the two induction equalities to the operation. The last three rules are validated by the corresponding laws of the algebra at the values of their operands. The endpoints of each case are obtained by evaluating the indices of that rule.
-/

theorem certDerSound {s t : CertTree} (d : CertDer s t) :
    certEq s t := by
  intro X M v
  induction d with
  | same t => rfl
  | back _ ih => exact ih.symm
  | chain _ _ a b => exact a.trans b
  | join _ _ a b =>
    rw [certVal, certVal, a, b]
  | left t => exact M.lid (certVal M v t)
  | right t => exact M.rid (certVal M v t)
  | turn x y z =>
    exact M.assoc (certVal M v x) (certVal M v y) (certVal M v z)

/-!
## Derived rules as reusable components

Congruence joins two rewrites at once. A search engine looking at one position would prefer a rule that acts at the marked hole in an arbitrary context. This is an opportunity to add convenience without enlarging the list of primitive cases in the soundness proof.

**Proposition 43.3 · A derived context rule.** A derivation between two fillings extends to a derivation between the corresponding filled contexts.

**Proof.** Induct on the context. At a hole return the supplied derivation. At a left frame join the recursively obtained derivation with reflexivity on the fixed right sibling. At a right frame put reflexivity on the left. This uses only two of the seven rules.
-/

theorem certDerLift {s t : CertTree} (d : CertDer s t)
    (c : CertHole) : CertDer (certPlug c s) (certPlug c t) := by
  induction c with
  | here => exact d
  | left c r ih => exact .join ih (.same r)
  | right l c ih => exact .join (.same l) ih

/-!
**Exercise 43.4 · A forbidden permutation.** Prove that the calculus cannot exchange slots zero and one in their two-letter product. Avoid induction on derivations.

**Solution.** A derivation would yield universal equality by soundness. Apply the recording model, or equivalently the frontier criterion. The words zero then one and one then zero differ at the first letter. The contradiction rules out all possible derivations, including those involving many insertions of units.
-/

theorem certForbidden :
    ¬ CertDer (.pair (.slot 0) (.slot 1))
      (.pair (.slot 1) (.slot 0)) := by
  intro d
  have e := (certComplete _ _).1 (certDerSound d)
  exact (by decide : [0, 1] ≠ [1, 0]) e

/-!
CertDer takes values in Prop. It certifies the existence of a derivation and supports reasoning by induction into propositions. A client who wants to count steps at run time needs ordinary data as well. Chapters 45 and 46 will specify a replay format whose successful runs produce derivability guarantees.
-/

/-!
# 44. From a decision to a derivation

There are now three questions about a pair of trees. Do they agree in every model? Do they produce equal frontiers? Is there a derivation using the seven rules? We know that a derivation implies universal equality, and that universal equality is equivalent to equal frontiers. One arrow would complete the circle.

To find the missing arrow, imagine that both trees have passed the frontier test but that the trees themselves are no longer available for simultaneous inspection. Each team can still rewrite its own tree to a representation of the common word. The choice of that representation must be deterministic. Adopt a right-associated chain ending in a unit, including the unit when the word has just one letter. The apparent inefficiency gives a particularly simple recursive clause.
-/

def certPack : List Nat → CertTree
  | [] => .one
  | i :: w => .pair (.slot i) (certPack w)

/-!
**Lemma 44.1 · A section of the frontier.** Taking the frontier of a packed word recovers the original word.

**Proof.** For the empty list the packed unit contributes no letter. For a word beginning in i, the frontier of its packing is the singleton i followed by the frontier of the packed tail. Induction replaces this latter frontier by the tail itself. Concatenating a singleton at the front gives the original word.
-/

theorem certUnpack (w : List Nat) :
    certWord (certPack w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [certPack, certWord, ih]
    rfl

/-!
**Lemma 44.2 · Joining packed words.** The product of the packings of u and w is derivably equal to the packing of their concatenation.

**Proof.** Induct on u. At the empty word the product has a unit on the left, so remove it. If u begins with i, the product starts with the product of slot i and the packing of the tail. Turn the outer product by associativity. We now have slot i applied to a product of two packings. Use reflexivity at slot i and the induction derivation on that product. The final tree is the prescribed packing.
-/

theorem certJoinPack (u w : List Nat) :
    CertDer (.pair (certPack u) (certPack w))
      (certPack (u ++ w)) := by
  induction u with
  | nil => exact .left _
  | cons i u ih =>
    exact .chain (.turn (.slot i) (certPack u) (certPack w))
      (.join (.same (.slot i)) ih)

/-!
This proof has the same shape as the seam lemma in Chapter 36. Here the intermediate nodes are trees and the equalities are derivations. Spotting the parallel saves a search for a rewrite strategy. In particular we know which argument should be the induction variable before looking at the proof state.

**Theorem 44.3 · Syntactic normalization.** Every input tree has a derivation to the packing of its own frontier.

**Proof.** Induct on the tree. Use reflexivity on the unit. For slot i, the target contains a trailing unit. Insert it by reversing right identity. At a product join the two induction derivations. Chain the result with the lemma joining packed words. The definition of frontier at a product identifies the final endpoint.
-/

theorem certNormalize (t : CertTree) :
    CertDer t (certPack (certWord t)) := by
  induction t with
  | one => exact .same .one
  | slot i => exact .back (.right (.slot i))
  | pair l r a b =>
    exact .chain (.join a b) (certJoinPack _ _)

/-!
## Closing the circle

**Theorem 44.4 · Completeness of the calculus.** Two trees have a derivation between them if and only if they agree in all models.

**Proof.** The forward implication is soundness. In the other direction the two frontiers agree by completeness of the frontier criterion. Normalize both trees syntactically. The equality of frontiers identifies the targets of the derivations. Chain the first derivation with the reverse of the second. No search over possible intermediate trees is necessary.
-/

theorem certCalculus (s t : CertTree) :
    CertDer s t ↔ certEq s t := by
  refine ⟨certDerSound, ?_⟩
  intro h
  have w := (certComplete _ _).1 h
  have d := certNormalize s
  rw [w] at d
  exact .chain d (.back (certNormalize t))

/-!
**Exercise 44.5 · Idempotence at the correct level.** Packing after taking a frontier is a tree operation. Show that applying this operation twice gives literally the same tree as applying it once. Does the operation return the original input on every tree?

**Solution.** The inner frontier of a packing cancels by the first lemma, leaving the once-normalized tree. On slot zero the operation builds a product of the slot with a unit, whose outer constructor differs from the original slot. The first conclusion concerns repeated processing of a canonical result. It imposes no such restriction on raw input.
-/

theorem certTwice (t : CertTree) :
    certPack (certWord (certPack (certWord t))) =
      certPack (certWord t) ∧
    certPack (certWord (.slot 0)) ≠ .slot 0 := by
  constructor
  · rw [certUnpack]
  · decide

/-!
Completeness for the calculus says that if an equation is universally true a derivation exists. It places no bound on the length of a shortest derivation. It also leaves open which subset of the rules should be made available in an executable replay program.
-/

/-!
# 45. A replay language for local edits

A search procedure reports that a unit was removed somewhere below the root. To check this report we want to know which occurrence and in what intermediate expression. Make the path part of the command. Each descent says whether to enter the left or the right child. At the chosen root allow just three actions, removal of a left unit, removal of a right unit and a turn from left grouping to right grouping.

A command is ordinary data. A checker takes a command and a source tree and returns either a new tree or failure. Failure means that at least one requested shape was absent. We distinguish it from a successful edit that happens to produce the same value in every model. Indeed every successful edit must have this latter property.
-/

inductive CertCmd where
  | dropL
  | dropR
  | rot
  | downL (k : CertCmd)
  | downR (k : CertCmd)
  deriving Repr

def certAct : CertCmd → CertTree → Option CertTree
  | .dropL, .pair .one t => some t
  | .dropR, .pair t .one => some t
  | .rot, .pair (.pair a b) c => some (.pair a (.pair b c))
  | .downL k, .pair l r =>
    (certAct k l).map (fun x => .pair x r)
  | .downR k, .pair l r =>
    (certAct k r).map (fun x => .pair l x)
  | _, _ => none

def certMiddle : CertTree :=
  .pair (.slot 0) (.pair (.slot 1) (.slot 0))

/-!
**Example 45.1 · Checking the path.** On the left tree of Chapter 38, descend left once and remove the right unit. Repeating this command at once fails.

**Proof.** The first descent reaches the product of slot zero and the unit, where the requested rule returns slot zero. The enclosing frame reinstates the original right subtree. The next left descent now reaches a slot, which has no right child. The rule therefore fails and the frame propagates failure.
-/

theorem certMoved :
    certAct (.downL .dropR) certLeft = some certMiddle ∧
    certAct (.downL .dropR) certMiddle = none := by
  exact ⟨rfl, rfl⟩

/-!
## A checker theorem with a success premise

To reason about a descent, first split on whether the current tree is a product. In the product case success of mapping a frame over an optional result reveals an actual child result. This is the same information a human reviewer would need to verify an edit. The child result comes with its own successful execution and an equation identifying the rebuilt tree.

**Theorem 45.2 · Successful actions are derivable.** Whenever executing a command on s returns t, the calculus derives the equation from s to t.

**Proof.** Induct on the command, allowing both trees to vary. For each of the three root actions inspect the source shape. An incompatible shape would return failure. For a compatible shape the result is determined, and the corresponding calculus rule applies. For a left descent the source must be a pair. Success gives a left result and a rebuilt pair with the original right sibling. Join the induction derivation on the left with reflexivity on the right. A right descent reverses these roles.
-/

theorem certAction (k : CertCmd) (s t : CertTree)
    (ok : certAct k s = some t) : CertDer s t := by
  induction k generalizing s t with
  | dropL =>
    cases s with
    | pair l r =>
      cases l <;> simp [certAct] at ok
      subst t
      exact .left _
    | _ => simp [certAct] at ok
  | dropR =>
    cases s with
    | pair l r =>
      cases r <;> simp [certAct] at ok
      subst t
      exact .right _
    | _ => simp [certAct] at ok
  | rot =>
    cases s with
    | pair l r =>
      cases l <;> simp [certAct] at ok
      subst t
      exact .turn _ _ _
    | _ => simp [certAct] at ok
  | downL k ih =>
    cases s with
    | pair l r =>
      rw [certAct, Option.map_eq_some_iff] at ok
      obtain ⟨x, h, rfl⟩ := ok
      exact .join (ih l x h) (.same r)
    | _ => simp [certAct] at ok
  | downR k ih =>
    cases s with
    | pair l r =>
      rw [certAct, Option.map_eq_some_iff] at ok
      obtain ⟨x, h, rfl⟩ := ok
      exact .join (.same l) (ih r x h)
    | _ => simp [certAct] at ok

/-!
**Corollary 45.3 · Checking independently.** A successful edit must also pass the frontier test between its source and its reported target.

**Proof.** Use the checker theorem to obtain a derivation, use soundness of the calculus, and then use the success specification of the frontier test. These stages give separate interfaces for diagnosing a discrepancy in a port of the checker.
-/

theorem certActionTest (k : CertCmd) (s t : CertTree)
    (ok : certAct k s = some t) : certTest s t = true := by
  exact (certTestLaw _ _).2 (certDerSound (certAction k s t ok))

/-!
**Exercise 45.4 · Ambiguous location.** Find two different successful root actions on the same input with the same result. Can a reviewer infer the original rule from the endpoints?

**Solution.** Take the product of two units. Removing the left unit returns a unit and removing the right one does too. These commands are distinct constructors. Thus endpoints suffice to check some properties of the equation while losing which occurrence was treated as redundant.
-/

theorem certAmbiguous :
    CertCmd.dropL ≠ .dropR ∧
    certAct .dropL (.pair .one .one) = some .one ∧
    certAct .dropR (.pair .one .one) = some .one := by
  exact ⟨(by intro h; cases h), rfl, rfl⟩

/-!
# 46. Replaying scripts on both sides

The target equation from Chapter 38 exposes a limitation of the command language. The last two factors on the left are grouped together. On the right they are grouped differently. Our turn command goes in just one direction. We can ask the producer to bring both sides to a meeting point, then let the proof of soundness reverse one of the resulting derivations.

A script is a list of commands interpreted from the head. Give an empty script the input tree as its result. To replay a nonempty script, first execute its head. Propagate failure immediately. If the head succeeds, replay the tail on the new tree. Thus the meaning of each path is relative to the shape produced by the preceding edits.
-/

def certReplay : List CertCmd → CertTree → Option CertTree
  | [], s => some s
  | k :: ks, s =>
    (certAct k s).bind (fun t => certReplay ks t)

/-!
**Lemma 46.1 · A seam for scripts.** Replaying concatenated scripts gives the result of replaying the first and continuing with the second only on success.

**Proof.** Induct on the first script with the input tree free. An empty first script immediately passes its input to the second. For a nonempty first script inspect the action of its head. On failure both sides fail. On success the induction hypothesis applies to the remaining commands with the newly returned tree as input.
-/

theorem certScripts (p q : List CertCmd) (s : CertTree) :
    certReplay (p ++ q) s =
      (certReplay p s).bind (fun t => certReplay q t) := by
  induction p generalizing s with
  | nil => rfl
  | cons k p ih =>
    rw [List.cons_append, certReplay, certReplay]
    cases certAct k s with
    | none => rfl
    | some t => exact ih t

/-!
**Theorem 46.2 · Replay soundness.** A successful replay gives a derivation in the seven-rule calculus from the input to the returned tree.

**Proof.** Induct on the script. For an empty list success identifies the two trees, so use reflexivity. For a nonempty list failure at the head would contradict success. In the remaining case the action theorem supplies a derivation to the intermediate tree. Apply induction to the tail starting from exactly that tree, then chain the two derivations.
-/

theorem certTrace (p : List CertCmd) (s t : CertTree)
    (ok : certReplay p s = some t) : CertDer s t := by
  induction p generalizing s with
  | nil =>
    have h : s = t := Option.some.inj ok
    exact h ▸ CertDer.same s
  | cons k p ih =>
    rw [certReplay] at ok
    cases h : certAct k s with
    | none => simp [h] at ok
    | some u =>
      rw [h] at ok
      exact .chain (certAction _ _ _ h) (ih u ok)

/-!
## Validating the meeting point

The producer can propose any intermediate tree. The checker requires actual success on both sides at that very tree. Merely comparing the two optional results would have a serious defect because both might be failures.

**Theorem 46.3 · Two-sided replay.** If scripts from s and t both return u successfully, then s and t agree universally.

**Proof.** Apply replay soundness to each script. The derivations end at u, so chain the first with the reverse of the second. Soundness of the calculus now gives universal equality.
-/

theorem certMeet (p q : List CertCmd) (s t u : CertTree)
    (a : certReplay p s = some u)
    (b : certReplay q t = some u) : certEq s t := by
  exact certDerSound (.chain (certTrace p s u a)
    (.back (certTrace q t u b)))

/-!
**Example 46.4 · Returning to the transformation goal.** Give scripts witnessing universal equality of the two concrete trees used for the first client call.

**Proof.** On the left descend left and remove the right unit. This produces the middle tree from Chapter 45. On the right turn at the root. This produces the very same three slots with the last two grouped together. The two successes supply the premises of the meeting theorem by computation.
-/

theorem certFirstMeeting : certEq certLeft certRight := by
  exact certMeet [.downL .dropR] [.rot]
    certLeft certRight certMiddle rfl rfl

/-!
**Exercise 46.5 · Matching errors.** Construct an invalid equation with two scripts whose optional results compare equal. Explain why the meeting theorem cannot be applied.

**Solution.** Use two distinct slots. Ask for a turn at the root of each. Both results are failure since neither tree has a pair at its root. Their frontiers differ, ruling out universal equality. For any candidate meeting tree, success on the first side alone would require failure to equal a present value, which is impossible.
-/

theorem certBadMeet :
    certReplay [.rot] (.slot 0) = certReplay [.rot] (.slot 1) ∧
    ¬ certEq (.slot 0) (.slot 1) := by
  refine ⟨rfl, ?_⟩
  intro h
  have e := (certComplete _ _).1 h
  exact (by decide : [0] ≠ [1]) e

/-!
**Exercise 46.6 · Relaying a checkpoint.** A first worker replays a script p on s and records the resulting tree t. A second worker claims a successful replay of q on t with result u. Prove that replaying the concatenation on s succeeds with u. Then show that a failure of p cannot be repaired by appending any q.

**Solution.** In the first case use the seam lemma and substitute the successful output of p. Binding a present value passes it to the continuation, leaving exactly the second worker's assertion. In the second case substitute failure for the first output. Binding an absent value gives failure regardless of the continuation. The first worker's output is therefore a suitable checkpoint only if the second worker really starts at that output.
-/

theorem certCheckpoint (p q : List CertCmd) (s t u : CertTree) :
    (certReplay p s = some t → certReplay q t = some u →
      certReplay (p ++ q) s = some u) ∧
    (certReplay p s = none → certReplay (p ++ q) s = none) := by
  constructor
  · intro head tail
    rw [certScripts, head]
    exact tail
  · intro head
    rw [certScripts, head]
    rfl

/-!
An important design choice is visible in the theorem type. The scripts need never be trusted to terminate a search or choose short paths. The replay function terminates by structural recursion on a finite script. Our calculus has a completeness theorem, while this chapter proves only soundness for the restricted replay language. Keeping those guarantees separate prevents a failed heuristic search from being used as negative mathematical evidence.
-/

/-!
# 47. Sharing through local definitions

The expression tree is a convenient specification and a poor storage format for some inputs. Think of a transformation being composed with itself, and the resulting transformation being composed with itself again. A source file might contain a sequence of short definitions, each referring twice to the preceding definition. Eager substitution turns that sequence into a much larger tree.

**Figure 47 · A new local binding.** The same old values remain accessible one place farther down the table. The saved value enters at the front.

Build a second language of plans. A plan either returns a tree or saves a tree and proceeds to another plan. Evaluate the saved tree in the current assignment. Make its value the new slot zero and shift every earlier entry up by one. Thus the old slot zero becomes slot one. The right side of a definition can use the entire preceding table but cannot refer to its own new binding. Each reference has a meaning because the initial assignment is total.
-/

inductive CertPlan where
  | done (t : CertTree)
  | save (rhs : CertTree) (body : CertPlan)

def certPush (a : A) (v : Nat → A) : Nat → A
  | 0 => a
  | i + 1 => v i

def certPlanVal (M : CertAlg A) : CertPlan → (Nat → A) → A
  | .done t, v => certVal M v t
  | .save rhs body, v =>
    certPlanVal M body (certPush (certVal M v rhs) v)

def certExpand : CertPlan → (Nat → CertTree) → CertTree
  | .done t, σ => certSub σ t
  | .save rhs body, σ =>
    certExpand body (certPush (certSub σ rhs) σ)

/-!
The final definition executes the very same sequence of updates with trees for entries. Each saved right side is expanded using the preceding assignments of trees to slots, with simultaneous substitution as in Chapter 41. It is important to specify this operation even when we plan to avoid running it. It describes precisely which input the old checker would have seen.

**Example 47.1 · A shifted reference.** Start with the slots themselves as trees. Save the product of the old slots zero and one. Then return the new slot zero multiplied by the new slot one. The expansion is the left-associated product of the original slots zero, one and zero.

**Proof.** Substitution against the initial table leaves the saved product unchanged. After pushing it, slot zero denotes that product and slot one denotes the old slot zero. Substitution into the return expression pairs these two entries.
-/

theorem certShift :
    certExpand (.save (.pair (.slot 0) (.slot 1))
      (.done (.pair (.slot 0) (.slot 1)))) CertTree.slot =
    .pair (.pair (.slot 0) (.slot 1)) (.slot 0) := by
  rfl

/-!
## The parallel tables argument

One table contains trees and another contains values. Relate them by requiring the second table to be the evaluation of the first under a fixed external assignment. This relation must be preserved by every instruction. Choose the invariant before induction so that the proof for a saved definition can use the hypothesis at an extended table.

**Lemma 47.2 · Mapping a table extension.** For any function f from A to B, applying f pointwise to a table extended by a gives the old mapped table extended by f a.

**Proof.** Use function extensionality and inspect the index. At zero both routes give f a. At the successor of i both give f applied to the old entry i. No algebraic properties of f are required.
-/

theorem certPushMap (f : A → B) (a : A) (v : Nat → A) :
    f ∘ certPush a v = certPush (f a) (f ∘ v) := by
  funext i
  cases i <;> rfl

/-!
**Theorem 47.3 · Expansion preserves evaluation.** Given an initial table σ of trees, expanding a plan and evaluating it at v yields the same value as running the plan on the table of evaluations of σ at v.

**Proof.** Induct on the plan with σ free. At a return this is exactly the substitution lemma. At a save, apply induction to the body with the extended table of trees. The table extension lemma moves evaluation inside the extension. The new head entry is the value of a substitution, which the substitution lemma rewrites as the evaluation of the saved right side on the old table of values. The resulting computation is the required save instruction.
-/

theorem certExpandLaw (M : CertAlg A) (v : Nat → A)
    (p : CertPlan) (σ : Nat → CertTree) :
    certVal M v (certExpand p σ) =
      certPlanVal M p (certVal M v ∘ σ) := by
  induction p generalizing σ with
  | done t => exact certSubVal M v σ t
  | save rhs body ih =>
    rw [certExpand, ih, certPushMap, certSubVal]
    rfl

/-!
**Exercise 47.4 · The initial environment.** Specialize the theorem to the table sending each i to slot i. Derive a way to calculate the frontier of the full expansion by running the plan in the recording algebra.

**Solution.** Evaluating slot i at v returns v i by definition. Thus the initial table of values in the theorem reduces to v itself. Now take the recording algebra and singleton assignment. Its interpretation of the expansion is the frontier, by the recording lemma. The result avoids construction of an expanded syntax tree, although its output word may still be long.
-/

theorem certPlanWord (p : CertPlan) :
    certWord (certExpand p CertTree.slot) =
      certPlanVal certLetters p certLetter := by
  rw [← certRecord, certExpandLaw]
  rfl

/-!
An implementation with partial initial tables would need a further invariant. In particular a source file with only two external names should either reject index three at entry or record what it denotes. Total initial assignments place this obligation on clients, which is harmless for universal identities and material for applications.
-/

/-!
# 48. When the answer itself is large

A common proposal after an expansion problem is to share more aggressively. Before implementing that proposal, measure the size of the result that the interface insists on returning. If it exports every letter of a word, even perfect sharing in intermediate calculations cannot make that word shorter.

Consider a plan containing n saves. Each one stores the current slot zero multiplied by itself. The return instruction asks for the newest slot zero. Fix the initial table of trees to consist of the original slots. Count a unit or slot node once and a pair node once in addition to its children. For a plan count the nodes of all its trees, including the return tree. This count leaves out the instructions themselves and the bit sizes of indices. Every index in this example is zero.
-/

def certDouble : Nat → CertPlan
  | 0 => .done (.slot 0)
  | n + 1 => .save (.pair (.slot 0) (.slot 0)) (certDouble n)

def certNodes : CertTree → Nat
  | .one => 1
  | .slot _ => 1
  | .pair l r => certNodes l + certNodes r + 1

def certSource : CertPlan → Nat
  | .done t => certNodes t
  | .save t p => certNodes t + certSource p

/-!
**Lemma 48.1 · The short description.** The source count of the n-save plan is three times n plus one.

**Proof.** At zero the one returned slot contributes one. The next save adds a product node and two leaves. The tail of the plan is the previous plan, whose size is given by induction. Adding three gives the required successor formula.
-/

theorem certDescription (n : Nat) :
    certSource (certDouble n) = 3 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [certDouble, certSource, ih]
    change 3 + (3 * n + 1) = _
    omega

/-!
**Lemma 48.2 · Length for an arbitrary head.** Run the n-save plan in the list algebra on any assignment w of words. Its output has length equal to the length of w zero times two to the power n.

**Proof.** The return instruction with no saves gives the initial head, and the power at zero is one. For a successor, first concatenate the head with itself. The remaining n saves now begin with a word of twice the old length. Apply induction at this new table. Multiply out the successor power and distribute multiplication over the sum of lengths. Both expressions give two copies of the old length times the old power.
-/

theorem certGrowth (n : Nat) (w : Nat → List Nat) :
    (certPlanVal certLetters (certDouble n) w).length =
      (w 0).length * 2 ^ n := by
  induction n generalizing w with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih =>
    rw [certDouble, certPlanVal, ih]
    change (w 0 ++ w 0).length * 2 ^ n = _
    rw [List.length_append, Nat.add_mul, Nat.pow_succ,
      ← Nat.mul_assoc, Nat.mul_two]

/-!
## A lower bound imposed by the interface

**Theorem 48.3 · Exponential output.** The n-save plan with the initial table of slots has source count three times n plus one and its expanded frontier contains exactly two to the power n letters.

**Proof.** The source count is the first lemma. By the expansion theorem the frontier is the value in the recording algebra at the singleton assignment. The second lemma applies with initial head length one. The left unit law for multiplication finishes the calculation.
-/

theorem certLarge (n : Nat) :
    certSource (certDouble n) = 3 * n + 1 ∧
    (certWord (certExpand (certDouble n) CertTree.slot)).length =
      2 ^ n := by
  refine ⟨certDescription n, ?_⟩
  rw [certPlanWord, certGrowth]
  exact Nat.one_mul _

/-!
If a protocol writes a separate letter record for every position, it must write this many records. A representation that lets two references point at one segment changes the protocol. The theorem places no such lower bound on that representation. Likewise equality of two enormous words is only a one-bit answer. It would take a different argument to give a lower bound for deciding equality.

**Exercise 48.4 · Counting the expanded tree.** Show that the number of letters in the frontier never exceeds the number of nodes of any expression tree. Conclude that the expansion in the previous theorem has at least two to the power n nodes.

**Solution.** Induct on trees. A unit has zero letters and a slot has one, each with one node. At a pair add the two induction inequalities using the length law for concatenation. The extra parent increases only the node count. Specialize this general bound to the expansion and substitute the computed length.
-/

theorem certBound (n : Nat) :
    (∀ t, (certWord t).length ≤ certNodes t) ∧
    2 ^ n ≤ certNodes (certExpand (certDouble n) CertTree.slot) := by
  have bound : ∀ t, (certWord t).length ≤ certNodes t := by
    intro t
    induction t with
    | one => decide
    | slot i => exact Nat.le_refl 1
    | pair l r a b =>
      rw [certWord, List.length_append, certNodes]
      omega
  exact ⟨bound, (certLarge n).2 ▸
    bound (certExpand (certDouble n) CertTree.slot)⟩

/-!
A useful exercise in reading resource specifications is to mark the unit of each measure. The recurrence for certSource counts syntax occurrences. The output theorem counts logical letter positions. The cell charges in Chapter 40 describe an implementation of concatenation. None is a byte count. For example, two entries pointing to a common immutable object could represent distinct occurrences without allocating two copies of that object. Expanding the tree in a pretty printer could still display both occurrences.

For measurements on real files, separate the cost of creating syntax from that of evaluating the algebra. A strict evaluator can compute each saved value once and share it among all subsequent references. Multiplying two large values still has a cost that depends on their representation. The next chapter deliberately chooses a smaller output for a different task, early rejection.
-/

/-!
# 49. A small model for early rejection

Imagine a queue of requests comparing large plans. Some differ simply because a factor was dropped. A reviewer who can detect such a difference before expanding the plans saves a potentially expensive calculation. We need a cheap necessary condition. Matching the lengths of the two words is an obvious candidate.

The recording algebra itself suggests how to compute this quantity. Taking length sends its empty word to zero and concatenation to addition. A map that preserves the unit and operation of two algebras is called a homomorphism. It can be pushed through a computation by translating the initial assignment and running the same syntax in the new algebra. Prove this for arbitrary homomorphisms before selecting length. A second user might want to count just one particular letter.
-/

structure CertHom (M : CertAlg A) (N : CertAlg B) where
  f : A → B
  unit : f M.e = N.e
  mul : ∀ x y, f (M.m x y) = N.m (f x) (f y)

def certSum : CertAlg Nat where
  e := 0
  m := Nat.add
  lid := Nat.zero_add
  rid := Nat.add_zero
  assoc := Nat.add_assoc

def certSizeMap : CertHom certLetters certSum where
  f := List.length
  unit := rfl
  mul _ _ := List.length_append

/-!
**Lemma 49.1 · Interpreting a tree twice.** For any homomorphism h from M to N, mapping an evaluation in M gives the evaluation in N with all slot values mapped by h.

**Proof.** Induct on the tree. Apply preservation of the unit at a unit leaf. At a slot the new assignment is defined to give the required image. At a product move the map across the operation by its multiplication law. The induction equalities identify the images of both arguments with the evaluations in the target.
-/

theorem certMapTree {M : CertAlg A} {N : CertAlg B}
    (h : CertHom M N) (v : Nat → A) (t : CertTree) :
    h.f (certVal M v t) = certVal N (h.f ∘ v) t := by
  induction t with
  | one => exact h.unit
  | slot i => rfl
  | pair l r a b =>
    rw [certVal, h.mul, a, b]
    rfl

/-!
**Theorem 49.2 · Interpreting a plan twice.** Mapping the output of a plan by h gives the output of that plan in the target algebra on the mapped initial table.

**Proof.** Induct on the plan while allowing the starting table to vary. For a return apply the tree lemma. For a save apply induction to the body on the extended table. Distribute the map over the table extension using Lemma 47.2. Rewrite the image of the newly saved value using the tree lemma. The new table is exactly the one required by the save in the target.
-/

theorem certMapPlan {M : CertAlg A} {N : CertAlg B}
    (h : CertHom M N) (p : CertPlan) (v : Nat → A) :
    h.f (certPlanVal M p v) = certPlanVal N p (h.f ∘ v) := by
  induction p generalizing v with
  | done t => exact certMapTree h v t
  | save rhs body ih =>
    rw [certPlanVal, ih, certPushMap, certMapTree]
    rfl

/-!
## One-sided evidence

Start every slot with weight one and execute the plan using only addition. For two inputs small enough to display, the plan returning slot zero has weight one, and the plan making one doubling save has weight two. Unequal weights give a negative certificate about universal equality. Equality of weights still leaves work to do.
-/

def certWeight (p : CertPlan) := certPlanVal certSum p (fun _ => 1)

/-!
**Corollary 49.3 · A numerical summary.** The weight of a plan equals the length of its expanded frontier.

**Proof.** Replace the frontier by the value of the plan in the recording algebra. Map the latter by the length homomorphism. In the resulting sum algebra every singleton has length one, so the mapped assignment is precisely the constant weight assignment.
-/

theorem certWeightLaw (p : CertPlan) :
    certWeight p =
      (certWord (certExpand p CertTree.slot)).length := by
  rw [certPlanWord]
  exact (certMapPlan certSizeMap p certLetter).symm

/-!
**Proposition 49.4 · Sound rejection.** If the weights of plans p and q differ, their expansions from the initial slots cannot be universally equal.

**Proof.** Suppose they were universally equal. Their frontiers would be identical. Apply the length function to that equality and use the weight law twice to contradict the given difference.
-/

theorem certReject (p q : CertPlan)
    (bad : certWeight p ≠ certWeight q) :
    ¬ certEq (certExpand p CertTree.slot)
      (certExpand q CertTree.slot) := by
  intro h
  apply bad
  rw [certWeightLaw, certWeightLaw, (certComplete _ _).1 h]

/-!
**Exercise 49.5 · An undetected reordering.** Give two plans of weight two with different expanded frontiers, using just slots zero and one, each once on each side. Does measuring the frequency of each slot separately resolve this example?

**Solution.** Return the two-letter words in opposite orders. Each has weight two. Each slot occurs once in both, so even the two separate counts agree. The expanded frontiers differ at the first position. Any method that only counts occurrences loses that position information.
-/

theorem certSameSize :
    ∃ p q : CertPlan, certWeight p = 2 ∧ certWeight q = 2 ∧
      certWord (certExpand p CertTree.slot) = [0, 1] ∧
      certWord (certExpand q CertTree.slot) = [1, 0] := by
  exact ⟨.done (.pair (.slot 0) (.slot 1)),
    .done (.pair (.slot 1) (.slot 0)), rfl, rfl, rfl, rfl⟩

/-!
The summary has its own resource assumptions. We used natural numbers with exact addition. Replacing them by a bounded counter with saturation would change the meaning of the summary and would call for a separate preservation argument. Also, on an input that always passes the summary, computing it might be pure overhead.
-/

/-!
# 50. An acceptance theorem for a service

We can now assemble a service for equations of plans. Two clients may use quite different sequences of local definitions. They agree on the numbering of external slots. The specification says that the two programs return equal values for every initial assignment in every algebra. Quantifying over external assignments matters. The local slots of the two programs need never agree during execution.

The service first compares weights. If these differ it rejects. Otherwise it runs both programs in the recording algebra, with the initial singleton assignment, and compares their output words. This design gives a short proof and an explicit family of costly inputs. It avoids building expansions, while retaining the potential for exponential word lengths identified in Chapter 48.
-/

def certPlanEq (p q : CertPlan) : Prop :=
  ∀ {X : Type} (M : CertAlg X) (v : Nat → X),
    certPlanVal M p v = certPlanVal M q v

def certAccept (p q : CertPlan) : Bool :=
  if certWeight p = certWeight q then
    decide (certPlanVal certLetters p certLetter =
      certPlanVal certLetters q certLetter)
  else false

/-!
**Lemma 50.1 · Changing representations.** Universal plan equality is equivalent to universal equality of the expanded trees obtained from the initial table of slots.

**Proof.** Fix an arbitrary algebra and assignment on either side of the desired equivalence. Evaluating an expansion with the slot table gives plan evaluation on the same external assignment by Theorem 47.3. Replace both evaluations by this rule. Each direction now applies the corresponding universal premise.
-/

theorem certBridge (p q : CertPlan) :
    certPlanEq p q ↔ certEq (certExpand p CertTree.slot)
      (certExpand q CertTree.slot) := by
  constructor
  · intro h X M v
    rw [certExpandLaw, certExpandLaw]
    exact h M v
  · intro h X M v
    have e := h M v
    rw [certExpandLaw, certExpandLaw] at e
    exact e

/-!
**Theorem 50.2 · The service contract.** Acceptance is equivalent to universal plan equality.

**Proof.** Translate the specification to the expanded trees and split on equality of weights. On the equal branch, the Boolean comparison succeeds exactly when the two recording values agree. These are the two expanded frontiers by Exercise 47.4. The completeness theorem for frontiers gives precisely the desired property. On the unequal branch, rejection is explicit in the program and the equation is impossible by Proposition 49.4. This accounts for every return path.
-/

theorem certService (p q : CertPlan) :
    certAccept p q = true ↔ certPlanEq p q := by
  rw [certBridge]
  unfold certAccept
  split
  · rw [certComplete, certPlanWord, certPlanWord]
    exact decide_eq_true_iff
  · rename_i bad
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (certReject p q bad h)

/-!
## The consumer's final obligation

The reification problem has survived every improvement to the algorithms. A correct service can still be invoked on the wrong input. For that reason the consumer's interface specifies an explicit pair of equations relating plans to concrete objects. The actual service call becomes one premise of an ordinary mathematical theorem.

**Corollary 50.3 · From plans to a client equality.** Suppose plans p and q pass the comparison. For any one algebra and initial table, if x and y are respectively their returned values, then x equals y.

**Proof.** Specialize the service contract to obtain equality of plan values at the supplied algebra and table. Precede this equality with the evidence for x and follow it with the reverse evidence for y.
-/

theorem certConsume (M : CertAlg A) (v : Nat → A)
    (p q : CertPlan) (x y : A)
    (a : x = certPlanVal M p v) (b : y = certPlanVal M q v)
    (ok : certAccept p q = true) : x = y := by
  exact a.trans (((certService p q).1 ok M v).trans b.symm)

/-!
**Example 50.4 · Eliminating a local definition.** In an arbitrary monoid, saving the product of a and b and then multiplying that saved value by a gives the same result as multiplying a by the product of b and a. Verify the equality by one call to the plan service.

**Proof.** Use initial slots zero and one for a and b. In the first plan, save their product and return the product of the newest slot and the shifted old slot zero. In the second, return the right-associated expression directly. Their weights are both three. Both recording outputs are zero, one, zero. The two reification equations and acceptance all hold by computation.
-/

theorem certRefactor (M : CertAlg A) (a b : A) :
    M.m (M.m a b) a = M.m a (M.m b a) := by
  let p := CertPlan.save (.pair (.slot 0) (.slot 1))
    (.done (.pair (.slot 0) (.slot 1)))
  let q := CertPlan.done
    (.pair (.slot 0) (.pair (.slot 1) (.slot 0)))
  exact certConsume M (certPush a (fun _ => b))
    p q _ _ rfl rfl rfl

/-!
**Exercise 50.5 · A common witness on all failures.** A service returns false but its log omits which comparison failed. Show that the recording model distinguishes the plan values anyway.

**Solution.** Suppose the two recording values agree. Interpret them as expanded frontiers. By completeness of the frontier these expansions are universally equal. Transfer this result back to plans and use the reverse direction of the service contract to deduce acceptance. The observed return value contradicts this. The argument handles early failure without reproducing the numerical test.
-/

theorem certServiceWitness (p q : CertPlan)
    (h : certAccept p q = false) :
    certPlanVal certLetters p certLetter ≠
      certPlanVal certLetters q certLetter := by
  intro e
  rw [← certPlanWord, ← certPlanWord] at e
  have ok : certAccept p q = true :=
    (certService p q).2 ((certBridge p q).2 (certReflect e))
  rw [h] at ok
  cases ok

/-!
**Exercise 50.6 · Distinguishing the rejection paths.** Construct one request that fails the numerical test and another that passes it but fails the final comparison. Explain why both belong in a regression suite even if that suite checks only the Boolean result.

**Solution.** Compare a returned unit with slot zero. The weights zero and one disagree. For the second pair compare slot zero with slot one. Each contributes weight one, yet the recorded singleton letters differ. Removing the final comparison and accepting solely by equal weight would keep the first outcome while corrupting the second. The test suite must also check the weights to detect if a change inadvertently ceases to exercise the intended branch.
-/

theorem certRegression :
    ∃ p q r : CertPlan, certWeight p ≠ certWeight q ∧
      certAccept p q = false ∧ certWeight q = certWeight r ∧
      certAccept q r = false := by
  exact ⟨.done .one, .done (.slot 0), .done (.slot 1),
    by decide, rfl, rfl, rfl⟩

/-!
## What to keep in a library

Preserve the service theorem, the consumer theorem and a small group of examples covering success, early rejection and late rejection. Keep the older frontier and expansion proofs available as a reference implementation. If a future team replaces the word comparison with a compressed procedure, the statement of the service contract gives it a clear target. If a team changes what the symbols mean, inspect the reification equations first.

The object checked here is a family of mathematical implications expressed in Lean. A file reader, a program constructing plans from an elaborated goal, a search heuristic producing scripts and a timing harness all have separate failure modes. In a live tactic the final proof should still be required to inhabit the original goal. Our examples achieve that by applying the consumer theorem directly to its declared endpoints.
-/

end

/-!
# 51. A ledger of exports

A group has divided the theory of finite graphs among three people. Ada works on paths. Ben takes responsibility for connected components. Cy maintains the examples that exercise both libraries. On Wednesday they have two developments called Path.reverse and no agreement about whether the endpoints of a path are explicit arguments. Each development builds with its own examples. What would count as one library containing both developments?

A first response is to ask for a list of all exported names. This would detect a collision at Path.reverse. It would also object to both libraries including a copy of the same definition of a graph. We would like to distinguish sharing from disagreement. Attach a record to each occupied name. In a ledger of signatures the record might contain a fully elaborated type. In a ledger for reproducing computations it might include the body of a definition as well. Choose the records before discussing agreement.

## Observations and extension

Let K be the type of keys and A the type of records. An environment assigns either no record or one record to each key. An observation is a positive report that a particular key holds a particular record. Write Extends e f, in that argument order, when every observation of e remains true in f. The smaller environment comes first. In particular absence conveys no promise about the future.
-/

section

variable {K A : Type}

abbrev TeamEnv (K A : Type) := K → Option A

def TeamExtends (e f : TeamEnv K A) : Prop :=
  ∀ k a, e k = some a → f k = some a

/-!
**Lemma 51.1 · Passing a report on.** Extension is reflexive and transitive. A report can pass through an intermediate environment even when that environment contains many unrelated declarations.

**Proof.** An environment can repeat any of its own reports. For transitivity fix a key and a record in the first environment. Use the first extension at that pair and feed the resulting report to the second extension. The pair stays fixed through both applications.
-/

theorem teamOrder (e f g : TeamEnv K A) :
    TeamExtends e e ∧
      (TeamExtends e f → TeamExtends f g → TeamExtends e g) := by
  constructor
  · exact fun _ _ h => h
  · exact fun ef fg k a h => fg k a (ef k a h)

/-!
**Theorem 51.2 · Recovery from positive data.** If e extends to f and f extends to e then e and f are equal.

**Proof.** Compare the environments at a key. If e contains a record there, forward extension determines the answer in f. If e has a vacancy, any record in f would travel backward to e and contradict the vacancy. Thus f is vacant there too. Apply function extensionality to the pointwise equalities.

It matters that queries distinguish every possible record. A test suite that inspects only two keys of a hundred will generally give equality only on those two keys. Full recovery here rests on a universally quantified hypothesis.
-/

theorem teamRecover {e f : TeamEnv K A}
    (ef : TeamExtends e f) (fe : TeamExtends f e) : e = f := by
  funext k
  cases he : e k with
  | some a => exact (ef k a he).symm
  | none =>
    cases hf : f k with
    | none => rfl
    | some a =>
      have bad := fe k a hf
      rw [he] at bad
      contradiction

/-!
## What an importer sees

Suppose Cy displays just the declarations used in the examples. Model the display by a decidable predicate on keys. A key that fails the test appears vacant in the display. Chapter 65 will compare observations on the keys relevant to each review.
-/

def teamView (s : K → Prop) [DecidablePred s]
    (e : TeamEnv K A) : TeamEnv K A :=
  fun k => if s k then e k else none

/-!
**Proposition 51.3 · A local extension test.** The display of e on s extends to f precisely when f preserves every observation of e at keys satisfying s.

**Proof.** Given the extension and a key passing the test, replace the answer of the display by the answer of e. This transfers the report. Conversely take a positive report of the display. On a selected key apply the proposed local test. At an unselected key the report asserts equality between a vacancy and an occupied slot, which is impossible.
-/

theorem teamViewTest (s : K → Prop) [DecidablePred s]
    (e f : TeamEnv K A) :
    TeamExtends (teamView s e) f ↔
      ∀ k, s k → ∀ a, e k = some a → f k = some a := by
  constructor
  · intro h k hk a ha
    exact h k a (by simp [teamView, hk, ha])
  · intro h k a ha
    by_cases hk : s k
    · exact h k hk a (by simpa [teamView, hk] using ha)
    · simp [teamView, hk] at ha

/-!
**Exercise 51.4 · An invisible convention.** Use Boolean keys for a graph declaration and a reversal declaration, in that order, with false standing for the graph. Exhibit two ledgers of natural numbers whose displays on the graph agree although neither extends to the other. Interpret the numbers as revision identifiers.

**Solution.** Keep revision zero for the graph and assign revisions one and two to reversal. Query each Boolean key to compare the displays. Both displays erase reversal. A forward extension would transport revision one to the slot occupied by two. A backward extension would transport two to the slot occupied by one. Each proposed equality fails by computation.
-/

theorem teamHidden :
    let e : TeamEnv Bool Nat := fun k => some (if k then 1 else 0)
    let f : TeamEnv Bool Nat := fun k => some (if k then 2 else 0)
    let s := fun k : Bool => k = false
    teamView s e = teamView s f ∧
      ¬ TeamExtends e f ∧ ¬ TeamExtends f e := by
  intro e f s
  refine ⟨?_, ?_, ?_⟩
  · funext k
    cases k <;> rfl
  · intro h
    have bad : some 2 = some (1 : Nat) := h true 1 rfl
    contradiction
  · intro h
    have bad : some 1 = some (2 : Nat) := h true 2 rfl
    contradiction

/-!
For an actual library we would ask a separate question about the choice of record. Revision identifiers can distinguish two copies of the same mathematical result. Conversely the same informal name could be reused after a change of type. The exercise isolates the cost of restricted observation even if everyone agrees on the interpretation of a record.
-/

/-!
# 52. Joining two libraries

Ada and Ben could adopt a convention that the paths library has priority at every contested key. The resulting environment will always exist. Its existence does little for Ben if a definition he used has disappeared. To state the real requirement we ask for two embeddings in the sense of Chapter 51, one from each input to the result.

Call two environments compatible when any pair of positive reports at the same key gives equal records. There is no obligation at a key reported by just one environment. This makes compatibility weaker than equality and suggests a test for the proposed priority rule.

## A deterministic implementation

Look in the first environment. If there is a record, return it. Otherwise return the answer of the second environment. Write this operation as over e f, with e in the foreground. It has a value even at incompatible inputs. We will specify exactly when that value serves both parties.
-/

def TeamCompat (e f : TeamEnv K A) : Prop :=
  ∀ k a b, e k = some a → f k = some b → a = b

def teamOver (e f : TeamEnv K A) : TeamEnv K A :=
  fun k => match e k with
    | some a => some a
    | none => f k

/-!
**Lemma 52.1 · Foreground guarantee.** Every e extends to over e f, with no condition on f.

**Proof.** Fix an observation in e. Substitute the observed record into the case distinction. The first alternative returns precisely that record and never inspects f. This direction of the guarantee is independent of the quality of the other input.
-/

theorem teamFront (e f : TeamEnv K A) :
    TeamExtends e (teamOver e f) := by
  intro k a h
  simp [teamOver, h]

/-!
**Proposition 52.2 · Testing the background.** For compatible e and f, the environment f extends to over e f.

**Proof.** Take a record b reported by f at k. A vacancy in e makes the merger pass this report straight through. If e reports a record a, use compatibility with both reports in hand. It identifies a with b. Substitute this equality in the foreground answer to complete the argument.
-/

theorem teamBack {e f : TeamEnv K A} (h : TeamCompat e f) :
    TeamExtends f (teamOver e f) := by
  intro k b hb
  cases he : e k with
  | none => simp [teamOver, he, hb]
  | some a =>
    have eq := h k a b he hb
    simp [teamOver, he, eq]

/-!
**Theorem 52.3 · Exact obstruction to integration.** Two environments are compatible if and only if there exists an environment to which both extend.

**Proof.** For sufficiency take the foreground construction, using the previous two results for its guarantees. For necessity take a common extension g. Transport any two reports at the same key into g. Both records are then returned by a single call to g. Compose the inverse of one equality with the other, and use injectivity of the constructor for an occupied slot.

The last step uses a design decision. A multimap could return a set containing two candidates, and two unequal records could both survive. Qualification of a name by a module path is another legitimate response. It changes the key type and with it the integration problem.
-/

theorem teamIntegrable (e f : TeamEnv K A) :
    TeamCompat e f ↔
      ∃ g, TeamExtends e g ∧ TeamExtends f g := by
  constructor
  · intro h
    exact ⟨teamOver e f, teamFront e f, teamBack h⟩
  · rintro ⟨g, eg, fg⟩ k a b ha hb
    exact Option.some.inj ((eg k a ha).symm.trans (fg k b hb))

/-!
## Can a common base help?

Suppose an integration service accepts a pair of branches whenever both extend the last published release. A new name introduced independently in each branch tests whether that rule is adequate. To remove the distraction of tracking names we can run the test on a type with only one key.

**Exercise 52.4 · Forking from a single release.** Construct two incompatible extensions of an empty release on one key. Show that even the weaker strategy of comparing each branch for compatibility with the base would accept both branches separately.

**Solution.** Store distinct Boolean records at the unique key. Any demand to transport a positive report from the empty release is vacuous. For the same reason each compatibility check with the base succeeds. Applying compatibility of the branches to their two records would make false equal to true. This witnesses a conflict that arose entirely after the fork.
-/

theorem teamFork :
    let b : TeamEnv Unit Bool := fun _ => none
    let e : TeamEnv Unit Bool := fun _ => some false
    let f : TeamEnv Unit Bool := fun _ => some true
    TeamExtends b e ∧ TeamExtends b f ∧
      TeamCompat b e ∧ TeamCompat b f ∧ ¬ TeamCompat e f := by
  intro b e f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k a h
    cases h
  · intro k a h
    cases h
  · intro k a c h
    cases h
  · intro k a c h
    cases h
  · intro h
    have bad : false = true := h () false true rfl rfl
    contradiction

/-!
For the graph project a useful review artifact is the pair of reports witnessing incompatibility, including the fully qualified key. The integrability theorem explains why another round of rearranging imports cannot resolve this particular disagreement while retaining both reports.

# 53. The least common release

The existence theorem leaves a surprising amount of freedom. A release manager could add several hundred unrelated declarations to a common extension. Even if none of them changes a reported answer, a reader trying to reconstruct the work would have a hard time telling which material was essential. A least extension contains exactly what the inputs force.

We will obtain a universal property of the foreground construction. In the order of extension an upper bound of e and f is an environment g receiving both. A least upper bound is itself an upper bound and extends to every upper bound. The word least is stronger than minimal. We must compare our candidate with all competitors, including those that introduce different names.

## Reasoning by elimination

To transport a report out of a merged ledger, first find out where it came from. This way of attacking a goal can be useful even before establishing that the inputs agree.

**Lemma 53.1 · Transport out of a merger.** If e and f both extend to g, then over e f extends to g.

**Proof.** Take a report of the merger at k. When e is vacant the report is exactly one from f, so use the second extension. When e contains a record the merged answer equals the answer of e. Rewrite the report as a report of e and use the first extension. Only the origin of the chosen answer was needed.
-/

theorem teamLeast {e f g : TeamEnv K A}
    (eg : TeamExtends e g) (fg : TeamExtends f g) :
    TeamExtends (teamOver e f) g := by
  intro k a ha
  cases he : e k with
  | none => exact fg k a (by simpa [teamOver, he] using ha)
  | some b =>
    apply eg k a
    simpa [teamOver, he] using ha

/-!
**Theorem 53.2 · Mapping property.** Given compatibility of e and f, the merger extends to any g exactly when e and f both extend to g. In particular it is a least upper bound.

**Proof.** In the forward direction take each input to the merger using the two guarantees from Chapter 52 and then continue to g. In the reverse direction transport out of the merger by the lemma. Taking g equal to the merger in the forward direction confirms the upper bound condition explicitly.
-/

theorem teamUniversal {e f : TeamEnv K A} (h : TeamCompat e f)
    (g : TeamEnv K A) :
    TeamExtends (teamOver e f) g ↔
      TeamExtends e g ∧ TeamExtends f g := by
  constructor
  · intro mg
    exact ⟨(teamOrder _ _ _).2 (teamFront e f) mg,
      (teamOrder _ _ _).2 (teamBack h) mg⟩
  · exact fun p => teamLeast p.1 p.2

/-!
**Corollary 53.3 · Independence of priority.** For compatible ledgers, reversing the priority gives the same environment.

**Proof.** First get compatibility in the opposite order by exchanging the two reports and reversing their equality. The reverse merger contains both inputs, so the original merger extends to it. For the reverse extension use the two guarantees of the original merger. The recovery theorem turns these extensions into equality. There is no need to inspect the branches of the implementation again.
-/

theorem teamSymm {e f : TeamEnv K A} (h : TeamCompat e f) :
    teamOver e f = teamOver f e := by
  have rev : TeamCompat f e :=
    fun k a b ha hb => (h k b a hb ha).symm
  apply teamRecover
  · exact teamLeast (teamBack rev) (teamFront f e)
  · exact teamLeast (teamBack h) (teamFront e f)

/-!
## Adding the examples library

Cy has a third ledger g. Checking compatibility of the proposed release with g after merging e and f would force the first pair to be assembled before Cy could begin a review. Instead we can compare the two input ledgers with g independently.

**Exercise 53.4 · Separate reviews.** Suppose that e is compatible with g and f is compatible with g. Prove that over e f is compatible with g. Does this conclusion alone certify that the merger successfully included both inputs?

**Solution.** Given the two reports to be compared, split according to whether the first key is occupied in e. At a vacancy the foreground rule returns the report from f and the second compatibility proof applies. At an occupied key use the first comparison. This proof works without compatibility between e and f themselves. For a failure of inclusion take the fork of Exercise 52.4 with g empty. Both comparisons with g succeed for lack of reports there. A common extension of the two branches is impossible by Theorem 52.3.
-/

theorem teamPairwise {e f g : TeamEnv K A}
    (eg : TeamCompat e g) (fg : TeamCompat f g) :
    TeamCompat (teamOver e f) g := by
  intro k a b ha hb
  cases he : e k with
  | none => exact fg k a b (by simpa [teamOver, he] using ha) hb
  | some c =>
    apply eg k a b _ hb
    simpa [teamOver, he] using ha

/-!
**Proposition 53.5 · Parentheses.** The foreground operation is associative, even when some reports disagree.

**Proof.** At a given key first examine e. If it is occupied both groupings return that answer. At a vacancy each grouping reduces to looking in f and then falling back to g. These are all the possible cases. Thus a test that only changes the parenthesization can miss a conflict entirely, whereas a change of priority can expose it.
-/

theorem teamAssoc (e f g : TeamEnv K A) :
    teamOver (teamOver e f) g = teamOver e (teamOver f g) := by
  funext k
  cases he : e k <;> simp [teamOver, he]

/-!
The graph team can now use a tree of mergers for three compatible libraries. They need all three pairwise comparisons to invoke the inclusion guarantees by this route. The associativity proof gives freedom to rebalance the tree, and the least upper bound property describes the mathematical content of its root.
-/

/-!
# 54. Naming a deletion

The maintainers decide to retire a deprecated name for concatenating paths. They send a copy of the paths library with that entry missing. A reader who overlays the new ledger on the old one gets the deprecated name back. The omission means that the new ledger has nothing to say at that key. To communicate a deletion, the sender has to say something.

Consider the three answers to a request for instructions at a key. Leave the old answer alone. Replace the old answer by a vacancy. Replace the old answer by a record a. They can be represented by nesting two optional types. The outer layer says whether there is an instruction. The inner layer gives the entire new answer to a lookup, including the possibility of absence.

## Fixed edits

A patch is an environment of instructions. Once the patch has been written, each instruction that is present has a fixed result. Applying the patch to a library performs a simultaneous update at every key. We use a fresh name for application to help the type checker and the reader distinguish it from merging two collections of instructions.
-/

abbrev TeamPatch (K A : Type) := TeamEnv K (Option A)

def teamApply (p : TeamPatch K A) (e : TeamEnv K A) :
    TeamEnv K A :=
  fun k => match p k with
    | none => e k
    | some v => v

def TeamWrites (p : TeamPatch K A) (k : K) : Prop :=
  ∃ v, p k = some v

/-!
**Example 54.1 · Retiring concatenate.** Use one key and the old record seven. An empty overlay retains the old record. A patch with a single deletion makes the key vacant. That patch writes the key even though the resulting environment is empty.

**Proof.** Over a vacant foreground the overlay immediately reads the old record. For the update, remove the outer occupied constructor and obtain the inner vacancy. The vacancy itself is the witness demanded by the definition of writing. Each calculation can be checked just by reducing the defining equations.
-/

theorem teamDelete :
    let e : TeamEnv Unit Nat := fun _ => some 7
    let p : TeamPatch Unit Nat := fun _ => some none
    teamOver (fun _ => none) e () = some 7 ∧
      teamApply p e () = none ∧ TeamWrites p () := by
  exact ⟨rfl, rfl, none, rfl⟩

/-!
**Lemma 54.2 · Outside the writes.** If a patch does not write a key, applying it leaves the answer there unchanged.

**Proof.** Examine the instruction at the key. The absent instruction gives precisely the original answer. A present instruction supplies a witness contradicting the hypothesis, regardless of the value it would install. In particular a deletion cannot slip past this test.
-/

theorem teamFrame {p : TeamPatch K A} (e : TeamEnv K A) (k : K)
    (h : ¬ TeamWrites p k) : teamApply p e k = e k := by
  cases hp : p k with
  | none => simp [teamApply, hp]
  | some v => exact False.elim (h ⟨v, hp⟩)

/-!
**Proposition 54.3 · Independent of the recipient.** At a key that a patch writes, applying the patch to any two input environments gives equal answers.

**Proof.** The hypothesis supplies a value v and an equality identifying the instruction with the request to install v. In both applications substitute that instruction. Both branches of the comparison now return v. The input environments contribute no information at this key.
-/

theorem teamConstant {p : TeamPatch K A} (e f : TeamEnv K A)
    (k : K) (h : TeamWrites p k) :
    teamApply p e k = teamApply p f k := by
  obtain ⟨v, hv⟩ := h
  simp [teamApply, hv]

/-!
## Replaying a delivery

Some delivery mechanisms can report a failure after the receiver has already applied a patch. The sender may then send it again. The useful algebraic question is what happens when the two applications are consecutive.

**Theorem 54.4 · Repetition.** Applying the same fixed patch twice in succession has the same effect as applying it once.

**Proof.** Compare answers separately at each key. With no instruction the second application leaves the first answer alone. With an instruction both the first and second applications return its payload. This proof has no hypothesis about how the first patch was produced. It does require the second patch to be exactly the same collection of instructions.
-/

theorem teamAgain (p : TeamPatch K A) (e : TeamEnv K A) :
    teamApply p (teamApply p e) = teamApply p e := by
  funext k
  cases hp : p k <;> simp [teamApply, hp]

/-!
**Exercise 54.5 · An interruption.** Give a patch p that deletes a key and a patch q that fills it. Starting from a vacant ledger, compare the sequences p followed by q, and p followed by q followed by p. Does the repetition rule allow the last delivery to be discarded?

**Solution.** At the only key let q install revision nine. Running p first simply repeats the vacancy. The next application fills it with nine. The extra delivery of p removes nine again. Equality of the two final environments would force an occupied answer to equal a vacancy. The intervening write invalidates the proposed use of the repetition rule.
-/

theorem teamInterrupted :
    let e : TeamEnv Unit Nat := fun _ => none
    let p : TeamPatch Unit Nat := fun _ => some none
    let q : TeamPatch Unit Nat := fun _ => some (some 9)
    teamApply q (teamApply p e) ≠
      teamApply p (teamApply q (teamApply p e)) := by
  intro e p q h
  have bad : some 9 = (none : Option Nat) := congrFun h ()
  contradiction

/-!
# 55. The algebra of fixed patches

Imagine receiving a stack of updates to the graph library over a slow connection. Applying each update to a complete environment before even reading the next one could be expensive. Is there a summary of two updates that we can compute without the original library?

At a key where the second patch gives an instruction, its answer wins. At every other key we fall back to the first patch. This is exactly the foreground operation of Chapter 52 applied one type level higher. Read over q p as the summary of first p, then q. Reversing the order in this sentence is an easy mistake when the mathematical notation is read aloud.

## The action law

We can use the action on environments as a specification of the summary operation. Checking the action law early is particularly important when a program stores a patch in a different order from the one in which it is displayed.

**Theorem 55.1 · Summarizing a pair.** The action of over q p on e equals the result of applying p to e and then applying q.

**Proof.** Compare the answers at k and split on the instruction from q. A present instruction is both the instruction of the summary and the final write in the sequence. At a vacancy the summary uses p, while the second application leaves the answer produced by p in place. In either case both sides agree pointwise.
-/

theorem teamAction (p q : TeamPatch K A) (e : TeamEnv K A) :
    teamApply (teamOver q p) e = teamApply q (teamApply p e) := by
  funext k
  cases h : q k <;> simp [teamApply, teamOver, h]

/-!
**Proposition 55.2 · Empty delivery.** The everywhere vacant patch is a two-sided identity for forming summaries and acts as the identity on environments.

**Proof.** When the empty patch has priority the summary immediately consults the other patch. When it has lower priority a present instruction is preserved and a missing instruction falls back to a vacancy. In the action the original answer at each key is preserved by definition. Along with associativity from Chapter 53, these identities make patches a monoid under overlay.
-/

theorem teamIdentity (p : TeamPatch K A) (e : TeamEnv K A) :
    let z : TeamPatch K A := fun _ => none
    teamOver z p = p ∧ teamOver p z = p ∧ teamApply z e = e := by
  intro z
  refine ⟨rfl, ?_, rfl⟩
  funext k
  cases hp : p k <;> simp [teamOver, hp, z]

/-!
## Identifying a patch by experiments

Can two distinct instruction ledgers have the same effect on every library? A deletion and an absent instruction are indistinguishable if we start with an empty slot. Testing on an occupied slot resolves that ambiguity. The next result uses two complete environments as probes, one everywhere vacant and one everywhere filled by a single chosen record. These are mathematical probes. Neither need satisfy any semantic constraints on the library.

-/

def teamProbe (u : Option (Option A)) (v : Option A) : Option A :=
  match u with
  | none => v
  | some w => w

/-!
**Lemma 55.3 · Two probes at one key.** Suppose a record a is available. If two optional instructions give equal results both on a vacancy and on the record a, they are equal instructions.

**Proof.** When both give instructions, the first probe already equates their payloads. When neither gives an instruction there is nothing to compare. If just one gives an instruction, its fixed payload must match the vacancy under the first test and the occupied slot under the second. That would identify two different constructors. We factor out a one-key evaluator to make the case split visible.
-/

theorem teamTwoTests (a : A) (u v : Option (Option A))
    (h : teamProbe u none = teamProbe v none)
    (g : teamProbe u (some a) = teamProbe v (some a)) : u = v := by
  cases u <;> cases v <;> simp [teamProbe] at h g ⊢
  · exact absurd (h.trans g.symm) (by simp)
  · exact absurd (h.symm.trans g) (by simp)
  · exact h

/-!
**Theorem 55.4 · Faithful action.** Given a record a, two patches with the same action on all environments are equal.

**Proof.** At each key evaluate the hypothesized equality on the everywhere vacant ledger and read the result at this key. Do the same for the ledger constantly holding a. By the definitions these are precisely the two tests of the lemma. It returns equality of the instructions. Function extensionality finishes the proof.
-/

theorem teamFaithful (a : A) (p q : TeamPatch K A)
    (h : ∀ e, teamApply p e = teamApply q e) : p = q := by
  funext k
  apply teamTwoTests a
  · exact congrFun (h (fun _ => none)) k
  · exact congrFun (h (fun _ => some a)) k

/-!
**Exercise 55.5 · A library without records.** On a single key take the record type to be empty. Find unequal patches whose actions agree on every environment.

**Solution.** Compare a missing instruction with a deletion. They differ in the outer constructor at the only key. Every environment is vacant there, because an occupied answer would contain an element of the empty type. Both actions therefore produce a vacancy. This also explains why a proof of faithfulness for arbitrary record types cannot simply conjure up the second probe.
-/

theorem teamNoRecord :
    let p : TeamPatch Unit Empty := fun _ => none
    let q : TeamPatch Unit Empty := fun _ => some none
    p ≠ q ∧ ∀ e, teamApply p e = teamApply q e := by
  intro p q
  constructor
  · intro eq
    have bad : none = some (none : Option Empty) := congrFun eq ()
    contradiction
  · intro e
    funext k
    change e k = none
    cases e k with
    | none => rfl
    | some a => cases a

/-!
# 56. Recovering the changes

Ada supplies the last public release b and a complete copy l of her new library. She has discarded the intermediate history. We can compute a patch by comparing the two answers at every key. If they agree, leave the instruction absent. If they differ, install the answer from l, including a vacancy when appropriate. Call this patch delta b l.

The word changes admits several interpretations. Ada may have removed and then restored the definition of a path while doing the work. A comparison of endpoints will say nothing about that event. Our specification concerns the smallest set of final writes sufficient to transform the supplied base into the supplied branch.

## A pointwise comparison

Assume equality of records is decidable. This assumption permits an executable branch on the equality of two lookup results. We do not need to enumerate the key type in order to define a function answering a query at a given key. Listing all changes would be a different task, requiring some means of searching the relevant keys.
-/

section

variable [DecidableEq A]

def teamDelta (b l : TeamEnv K A) : TeamPatch K A :=
  fun k => if l k = b k then none else some (l k)

/-!
**Lemma 56.1 · Exact footprint.** The difference patch from b to l writes k exactly when the branch and base answers there differ.

**Proof.** When the two answers agree the instruction is vacant, so an occupied instruction would equate different constructors. When the answers differ, the branch answer itself witnesses that the instruction is present. The comparison is between entire optional answers, so deleting a previously occupied key is covered by the second case.
-/

theorem teamChanged (b l : TeamEnv K A) (k : K) :
    TeamWrites (teamDelta b l) k ↔ l k ≠ b k := by
  by_cases h : l k = b k <;> simp [TeamWrites, teamDelta, h]

/-!
**Theorem 56.2 · Reconstruction.** Applying delta b l to its own base b returns the branch l.

**Proof.** Fix a key. In the equality branch the patch does nothing, leaving a base answer equal to the desired branch answer. In the inequality branch the instruction installs that desired answer directly. Extensionality gives equality of the resulting environments.
-/

theorem teamReconstruct (b l : TeamEnv K A) :
    teamApply (teamDelta b l) b = l := by
  funext k
  by_cases h : l k = b k <;> simp [teamApply, teamDelta, h]

/-!
**Theorem 56.3 · Least footprint.** Suppose p applied to b gives l. Then every key written by delta b l is written by p.

**Proof.** Take such a key. The exact footprint lemma says that the branch answer differs from the base answer. If p makes no request at that key, the frame lemma gives equality with the base after applying p. Substituting the reconstruction hypothesis contradicts the difference. This shows containment in every competing footprint, a stronger statement than a comparison of cardinalities.
-/

theorem teamNecessary {b l : TeamEnv K A} {p : TeamPatch K A}
    (hp : teamApply p b = l) (k : K)
    (hw : TeamWrites (teamDelta b l) k) : TeamWrites p k := by
  by_cases h : TeamWrites p k
  · exact h
  · have eq := teamFrame b k h
    rw [hp] at eq
    exact False.elim ((teamChanged b l k).mp hw eq)

/-!
## Is there a second minimum?

A least set of keys would be of limited help if many different instructions on those keys attained it. We can strengthen the theorem to uniqueness. Call a patch economical at b if every instruction it contains produces an actual change on that base. Economy is a relation to the recipient. A request to delete a key can be economical on one release and redundant on another.

**Exercise 56.4 · Characterizing the economical patch.** Suppose p sends b to l and every key it writes has different answers in l and b. Prove p equals delta b l. Try splitting on the actual instruction before testing whether the two answers agree.

**Solution.** At a missing instruction the reconstruction hypothesis equates the branch answer to the base answer, so the difference patch also gives no instruction. At a present instruction carrying v, reconstruction gives v equal to the branch answer. Economy supplies the inequality that forces the difference patch to issue an instruction. Its payload is therefore v as required. These pointwise equalities determine the whole patch.
-/

theorem teamUnique {b l : TeamEnv K A} {p : TeamPatch K A}
    (hp : teamApply p b = l)
    (small : ∀ k, TeamWrites p k → l k ≠ b k) :
    p = teamDelta b l := by
  funext k
  have eq := congrFun hp k
  cases h : p k with
  | none =>
    have same : b k = l k := by simpa [teamApply, h] using eq
    simp [teamDelta, same.symm]
  | some v =>
    have out : v = l k := by simpa [teamApply, h] using eq
    have diff := small k ⟨v, h⟩
    simp [teamDelta, diff, out]

/-!
Consider now a reviewer handed only this economical patch. It conveys neither the old value of a changed slot nor any evidence about choices made using unchanged slots. A reviewer concerned about those choices must also obtain the base or a suitable record of the observations used in forming the patch. We first study what can be achieved when both branches identify the same base.

# 57. A three-way merge

Ben and Ada independently update the paths library. Comparing the two final copies finds a disagreement at the statement of the identity path law. Looking at the common release shows that Ben left the law exactly as it was. There is a natural way to retain Ada's change here. A disagreement between two complete copies is therefore a poor test for conflict when both descend from a common version.

At a key with base answer b and branch answers l and r, the elementary three-way rule accepts if l equals b, r equals b, or l equals r. It rejects only a pair of distinct new answers. A requested deletion and a requested revision can be such a pair.

## Why this rule works

Instead of implementing another merging algorithm, compare the two difference patches using compatibility from Chapter 52. The records in this comparison are optional answers, so a present deletion counts as a real report.
-/

def TeamThree (b l r : TeamEnv K A) : Prop :=
  ∀ k, l k = b k ∨ r k = b k ∨ l k = r k

/-!
**Theorem 57.1 · The three-way test.** The elementary rule holds at all keys if and only if delta b l and delta b r are compatible.

**Proof.** Suppose both patches issue an instruction at a key. The footprint lemma excludes equality of either branch with the base. The rule leaves equality of the two branch answers. Each instruction carries its branch answer, so their payloads agree. Conversely, if either branch matches the base the rule accepts immediately. Otherwise both instructions are present, and compatibility identifies the two branch answers.
-/

theorem teamCriterion (b l r : TeamEnv K A) :
    TeamThree b l r ↔
      TeamCompat (teamDelta b l) (teamDelta b r) := by
  constructor
  · intro rule k u v hu hv
    have hl := (teamChanged b l k).mp ⟨u, hu⟩
    have hr := (teamChanged b r k).mp ⟨v, hv⟩
    have eq := ((rule k).resolve_left hl).resolve_left hr
    simp [teamDelta, hl] at hu
    simp [teamDelta, hr] at hv
    exact hu.symm.trans (eq.trans hv)
  · intro h k
    by_cases hl : l k = b k
    · exact Or.inl hl
    by_cases hr : r k = b k
    · exact Or.inr (Or.inl hr)
    exact Or.inr (Or.inr (h k _ _ (by simp [teamDelta, hl])
      (by simp [teamDelta, hr])))

/-!
**Corollary 57.2 · Order of replay.** Under the three-way rule, applying the right difference patch to the left branch yields the same environment as applying the left difference patch to the right branch.

**Proof.** Represent each branch by replaying its patch on the base. The action law summarizes each of the two resulting sequences. By the criterion the patches are compatible. Thus reversing the priority of the summary leaves it unchanged. Apply this equality to the common base and undo the action law.
-/

theorem teamReplay {b l r : TeamEnv K A} (h : TeamThree b l r) :
    teamApply (teamDelta b r) l = teamApply (teamDelta b l) r := by
  have eq := teamSymm ((teamCriterion b l r).mp h)
  have out := congrArg (fun p => teamApply p b) eq
  simpa only [teamAction, teamReconstruct] using out.symm

/-!
## A diagnostic test

Suppose we have access to both proposed outputs but no direct conflict report. Does agreement of these outputs suffice to validate the elementary rule? The faithful action theorem used two probes to distinguish arbitrary patches. Here the two patches have a special form.

**Proposition 57.3 · One common base suffices.** If the two replays in Corollary 57.2 agree, the elementary rule holds.

**Proof.** Work at a key where both branches differ from the base, since the other cases are automatic. Each replay then ends with an instruction. The first writes the right answer and the second writes the left answer. Equality at this key gives exactly the remaining comparison in reverse order. This argument includes the case where one of the final answers is vacant.
-/

theorem teamDetect {b l r : TeamEnv K A}
    (h : teamApply (teamDelta b r) l = teamApply (teamDelta b l) r) :
    TeamThree b l r := by
  intro k
  by_cases hl : l k = b k
  · exact Or.inl hl
  by_cases hr : r k = b k
  · exact Or.inr (Or.inl hr)
  have eq := congrFun h k
  exact Or.inr (Or.inr (by
    simpa [teamApply, teamDelta, hl, hr] using eq.symm))

/-!
**Exercise 57.4 · Deleting a revised name.** Starting at revision one of a single declaration, let Ada delete the declaration while Ben changes it to revision two. Compute both replays and disprove the three-way rule.

**Solution.** The right patch installs two even on an empty slot. The left patch removes the slot even if it has been revised. The respective final answers are two and a vacancy. If the test passed, the replay theorem would equate these answers. Their different constructors give a contradiction.
-/

theorem teamReviseDelete :
    let b : TeamEnv Unit Nat := fun _ => some 1
    let l : TeamEnv Unit Nat := fun _ => none
    let r : TeamEnv Unit Nat := fun _ => some 2
    teamApply (teamDelta b r) l () = some 2 ∧
      teamApply (teamDelta b l) r () = none ∧ ¬ TeamThree b l r := by
  intro b l r
  refine ⟨rfl, rfl, ?_⟩
  intro ok
  have bad : some 2 = (none : Option Nat) :=
    congrFun (teamReplay ok) ()
  contradiction

end

/-!
The rule answers a narrow but useful question about final answers at a single key. It says nothing about relations between keys. For the graph project the most important relation may be between a theorem and the particular definition of a path that occurs in its proof. We will deliberately break such a relation next.
-/

/-!
# 58. Two harmless deletions

For a transition period the graph library offers two entry points for constructing a path, an older constructor and a newer one. A compatibility layer for the examples will use either. It requires at least one. Ada sees the new constructor and removes the old one as obsolete. Ben sees the old constructor and withdraws the new one for repair. Each author has an entirely satisfactory local build.

We will model just the exports here. Use false as the key for the old constructor, true for the new one, and a trivial record to indicate presence. Write Ready for the requirement of the compatibility layer. Its two alternatives make a small laboratory for the phenomenon called write skew. The branches make disjoint changes after observations of the same base. The changes together can violate an invariant observed in each branch separately.
-/

def teamBoth : TeamEnv Bool Unit := fun _ => some ()

def teamNew : TeamEnv Bool Unit :=
  fun k => if k then some () else none

def teamOld : TeamEnv Bool Unit :=
  fun k => if k then none else some ()

def TeamReady (e : TeamEnv Bool Unit) : Prop :=
  e false = some () ∨ e true = some ()

/-!
**Example 58.1 · Every local check passes.** The base and both branches satisfy Ready. The elementary three-way test from Chapter 57 also succeeds.

**Proof.** The old entry witnesses readiness in the base and in the branch retaining only the old constructor. The other branch uses the new entry. At the old key Ben kept the base answer. At the new key Ada kept it. In each instance one of the first two alternatives of the three-way rule applies.
-/

theorem teamLocalChecks :
    TeamReady teamBoth ∧ TeamReady teamNew ∧ TeamReady teamOld ∧
      TeamThree teamBoth teamNew teamOld := by
  refine ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl, ?_⟩
  intro k
  cases k with
  | false => exact Or.inr (Or.inl rfl)
  | true => exact Or.inl rfl

/-!
**Counterexample 58.2 · The combined failure.** Neither replay of the accepted pair satisfies Ready.

**Proof.** Replay Ben's branch difference on Ada's version. The old key remains absent and the new key is deleted. Both witnesses of readiness are impossible. For the other order invoke equality of the replay results using the successful three-way check. A proof of readiness would transport to the first order and give the same contradiction.
-/

theorem teamSkew :
    ¬ TeamReady (teamApply (teamDelta teamBoth teamOld) teamNew) ∧
    ¬ TeamReady
      (teamApply (teamDelta teamBoth teamNew) teamOld) := by
  have eq := teamReplay teamLocalChecks.2.2.2
  rw [← eq]
  have fail :
      ¬ TeamReady
        (teamApply (teamDelta teamBoth teamOld) teamNew) := by
    rintro (h | h) <;> cases h
  exact ⟨fail, fail⟩

/-!
## Recording the question that was asked

Ada's decision relied on observing the new constructor. Retaining just the list of writes loses that fact. For a predicate s on keys, say that two environments agree on s if their complete answers coincide at each selected key. This includes equality of negative answers. For example a generator that creates a name only when it is free has read an absence.

Call two predicates apart when they are never true at the same key. This convention is directional in the formula, which allows us to apply it directly to a hypothesis identifying a key that was read.
-/

def TeamAgree (s : K → Prop) (e f : TeamEnv K A) : Prop :=
  ∀ k, s k → e k = f k

def TeamApart (s t : K → Prop) : Prop :=
  ∀ k, s k → ¬ t k

/-!
**Lemma 58.3 · A sufficient preservation test.** If the keys in s are apart from the writes of p, the original environment and the patched environment agree on s.

**Proof.** Fix any selected key. The separation hypothesis excludes an instruction there. The frame lemma of Chapter 54 gives the original answer after application. Reverse this equality to place the earlier environment on the left.
-/

theorem teamPreserve {s : K → Prop} {p : TeamPatch K A}
    (h : TeamApart s (TeamWrites p)) (e : TeamEnv K A) :
    TeamAgree s e (teamApply p e) := by
  intro k hk
  exact (teamFrame e k (h k hk)).symm

/-!
**Exercise 58.4 · Finding the missing edge.** Let Ada's read set be the singleton containing the new constructor. Show that it intersects the writes of Ben's difference patch. Find a witness that the observed answer actually changed, since an intersection alone need not imply a change for an arbitrary patch.

**Solution.** The key true is selected by definition. Ben's patch contains an instruction there whose payload is a vacancy. This positive instruction contradicts separation. In the original environment the answer is occupied. In the patched environment the answer is absent. Applying the proposed agreement at true would equate those two constructors.
-/

theorem teamMissingRead :
    let s := fun k : Bool => k = true
    let p := teamDelta teamBoth teamOld
    ¬ TeamApart s (TeamWrites p) ∧
      ¬ TeamAgree s teamBoth (teamApply p teamBoth) := by
  intro s p
  constructor
  · intro h
    exact h true rfl ⟨none, rfl⟩
  · intro h
    have bad : some () = (none : Option Unit) := h true rfl
    contradiction

/-!
The read set belongs to the reasoning that produced the decision. It may include a design requirement discussed in a review, completely outside the source file. An automatic test based only on syntactic references needs a justification that its observations cover such requirements, or the project needs additional integration checks.

# 59. Jobs that inspect their inputs

Change the maintenance policy. Before deleting a constructor, inspect the library that is actually about to receive the deletion. Issue the instruction only when the other constructor is still available. This policy can adjust to a preceding update. A fixed patch from an old branch cannot do that by itself.

**Figure 59 · Stability of the decisions.** The two routes through the square apply the same two jobs in reverse orders. Its lower right corner can be given a single name once the hypotheses of Theorem 59.3 hold.

Model a job j by a function from environments to patches. Its execution on e first computes j e and then applies that patch to e. A predicate s covers its reads when agreement on s always gives equality of the resulting instructions. This is a semantic condition. It permits an implementation to consult extra inputs if its answer is independent of them.

## Separating the decisions

We need two kinds of evidence. First, the decision of each job should survive the action of the other. Second, when both decisions are fixed the two patches should be compatible. By distinguishing these obligations we can allow two authors to write the same answer at a shared key.
-/

abbrev TeamJob (K A : Type) := TeamEnv K A → TeamPatch K A

def teamExec (j : TeamJob K A) (e : TeamEnv K A) : TeamEnv K A :=
  teamApply (j e) e

def TeamReads (j : TeamJob K A) (s : K → Prop) : Prop :=
  ∀ e f, TeamAgree s e f → j e = j f

/-!
**Lemma 59.1 · Stable decision.** Suppose s covers the reads of j and is apart from the instructions issued by i at e. Running i at e leaves the decision of j unchanged.

**Proof.** The preservation test gives agreement on s between e and the result of executing i. Apply read coverage to that pair of inputs, then reverse the resulting equality. The separation assumption concerns the actual instructions issued at e. This local version can be easier to prove than a statement covering every possible environment.
-/

theorem teamStable {i j : TeamJob K A} {s : K → Prop}
    {e : TeamEnv K A} (read : TeamReads j s)
    (apart : TeamApart s (TeamWrites (i e))) :
    j (teamExec i e) = j e := by
  exact (read e _ (teamPreserve apart e)).symm

/-!
**Proposition 59.2 · Disjoint writers.** If the writes of p are apart from those of q then p and q are compatible.

**Proof.** Suppose two reports are given at the same key. The first witnesses a write by p and the second a write by q. Separation denies the second as soon as we supply the first. Consequently there is no instance in which we have to compare different payloads.
-/

theorem teamSeparate {p q : TeamPatch K A}
    (apart : TeamApart (TeamWrites p) (TeamWrites q)) :
    TeamCompat p q := by
  intro k u v hu hv
  exact False.elim (apart k ⟨u, hu⟩ ⟨v, hv⟩)

/-!
**Theorem 59.3 · A commuting square at one input.** Let s and t cover the reads of i and j respectively. At e assume that i leaves the keys in t untouched, j leaves the keys in s untouched, and their proposed patches are compatible. Then executing i followed by j and executing j followed by i give the same environment.

**Proof.** By stability the second decision in either sequence is precisely the decision that would have been made in the original environment. Substitute these equalities, keeping the input of each application distinct from the input used for its decision. Summarize the two pairs of patches by the action law. Compatibility makes the two summaries equal by priority independence. Applying them to e proves the claim.

This proof displays the intermediate expressions in a calculation. In its first line j is evaluated at e while its patch acts on the result of i. The difference between those two inputs is the whole point of the stability argument.
-/

theorem teamSquare {i j : TeamJob K A} {s t : K → Prop}
    {e : TeamEnv K A} (ri : TeamReads i s) (rj : TeamReads j t)
    (ai : TeamApart t (TeamWrites (i e)))
    (aj : TeamApart s (TeamWrites (j e)))
    (c : TeamCompat (i e) (j e)) :
    teamExec j (teamExec i e) = teamExec i (teamExec j e) := by
  have hj := teamStable (i := i) rj ai
  have hi := teamStable (i := j) ri aj
  calc
    _ = teamApply (j e) (teamExec i e) := by
      exact congrArg (fun p => teamApply p (teamExec i e)) hj
    _ = teamApply (teamOver (j e) (i e)) e :=
      (teamAction _ _ _).symm
    _ = teamApply (teamOver (i e) (j e)) e := by rw [teamSymm c]
    _ = teamApply (i e) (teamExec j e) := teamAction _ _ _
    _ = _ := congrArg (fun p => teamApply p (teamExec j e)) hi.symm

/-!
## How sharp is the test?

**Exercise 59.4 · A conservative estimate.** Give a job with the entire key set as a valid read cover and with a nonempty write set. Show that executing this job twice has the same effect as executing it once despite the failure of separation.

**Solution.** Use the constant job that always deletes the only key. Any read cover is valid because the decision function ignores its input. The full cover meets the deletion at the only key. Exchanging the two copies leaves the expression for the final environment literally unchanged, and the repetition rule even permits collapsing them into one. A needlessly large read cover can therefore rule out a sound scheduling optimization.
-/

theorem teamOverestimate :
    let j : TeamJob Unit Bool := fun _ _ => some none
    let s := fun _ : Unit => True
    TeamReads j s ∧ ∀ e,
      ¬ TeamApart s (TeamWrites (j e)) ∧
      teamExec j (teamExec j e) = teamExec j e := by
  intro j s
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro e
  exact ⟨fun h => h () trivial ⟨none, rfl⟩, teamAgain (j e) e⟩

/-!
To justify a sequence of interchanges we must know at which input each interchange takes place. A proof for one original snapshot could fail at the next intermediate state. In the next chapter we impose a stronger, uniform hypothesis and study the freedom this buys the scheduler.
-/

end

/-!
# 60. Certificates for reordering work

Cy proposes to move the examples build earlier so it can overlap a long computation of graph invariants. A reviewer wants evidence that no job will observe a different result as a consequence. The first question is which results must be recorded in the state. If the reviewer needs identical diagnostic logs as well as identical exports, put the logs in the state. Swapping two messages might then be a genuine change. Here we study equality of the chosen final state.

Abstract away the details of the library. Let J be a type of job labels and S a type of states. Each label denotes a total function on states. A schedule is a list of labels in execution order. Evaluating a schedule on a state performs its first job, then feeds the result to the remaining list. Include failures explicitly as states if they are observable.

## Sequential evaluation
-/

section

variable {J S : Type}

def teamRun (step : J → S → S) : List J → S → S
  | [], x => x
  | j :: js, x => teamRun step js (step j x)

/-!
**Lemma 60.1 · A cut in a schedule.** Running the concatenation of u and v gives the result of running u and then running v on the resulting state.

**Proof.** Induct on u with an arbitrary initial state. If u is empty, the two expressions both run v on that state. For a first job j, both sides perform it immediately. Apply the induction hypothesis to its output. Holding the original input fixed during induction would give a hypothesis about the wrong state.
-/

theorem teamCut (step : J → S → S) (u v : List J) (x : S) :
    teamRun step (u ++ v) x =
      teamRun step v (teamRun step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons j js ih => exact ih (step j x)

/-!
Choose a relation I recording pairs that the scheduler may exchange. Require a mathematical justification of each permitted exchange at every input. Chapter 59 gives one method for building such a justification when the states are environments.

Define a certificate relating two schedules by three constructors. We may keep a schedule unchanged. We may exchange a permitted adjacent pair between an arbitrary beginning and end. Finally we may concatenate two certificates at their common intermediate schedule. The exchanged jobs need not commute with anything outside the pair.
-/

def TeamIndependent (step : J → S → S) (i : J → J → Prop) :
    Prop := ∀ a b, i a b → ∀ x, step b (step a x) = step a (step b x)

inductive TeamPlan (i : J → J → Prop) : List J → List J → Prop
  | stay (u) : TeamPlan i u u
  | swap (u v) (a b) : i a b →
      TeamPlan i (u ++ a :: b :: v) (u ++ b :: a :: v)
  | chain {u v w} :
      TeamPlan i u v → TeamPlan i v w → TeamPlan i u w

/-!
**Theorem 60.2 · Soundness of exchange certificates.** If every permitted exchange is justified, any two schedules related by a certificate produce equal final states at every input.

**Proof.** Induct on the certificate. An unchanged schedule gives reflexivity. In an exchange, cut both runs immediately before the adjacent pair. They now enter the pair at exactly the same state. Uniform independence equates the two possible outputs of the pair. Applying the common remaining schedule preserves equality. For a chain compose the two equalities through the intermediate result.
-/

theorem teamPlanSound {step : J → S → S} {i : J → J → Prop}
    (law : TeamIndependent step i) {u v : List J}
    (plan : TeamPlan i u v) (x : S) :
    teamRun step u x = teamRun step v x := by
  induction plan with
  | stay => rfl
  | swap p q a b h =>
    rw [teamCut, teamCut]
    exact congrArg (teamRun step q) (law a b h (teamRun step p x))
  | chain _ _ ih jh => exact ih.trans jh

/-!
**Example 60.3 · Moving a check forward.** Let c be a check allowed to cross b and a in that order. Construct a certificate moving c to the front of the schedule a, b, c, while keeping a before b.

**Proof.** Use the prefix consisting of a and an empty suffix to exchange b with c. Then use an empty prefix and the suffix consisting of b to exchange a with c. The intermediate schedule a, c, b matches exactly at the composition point. We have used no assumption about the relative order of a and b.
-/

theorem teamAdvance {i : J → J → Prop} {a b c : J}
    (bc : i b c) (ac : i a c) : TeamPlan i [a,b,c] [c,a,b] := by
  exact .chain (.swap [a] [] b c bc) (.swap [] [b] a c ac)

/-!
**Exercise 60.4 · Counting jobs is insufficient.** Give two schedules that are permutations of one another and a deterministic action for which they yield different final states. What does this imply for certifying arbitrary permutations by the exchange method?

**Solution.** Use Boolean labels and let each label overwrite the state with itself. Run false then true, and then consider the reverse order. The permutation proof exchanges the two adjacent entries. The last label in each run determines the result. The resulting difference excludes any exchange certificate between them for any justified independence relation by Theorem 60.2.
-/

theorem teamCounts :
    let step := fun a _ : Bool => a
    [false,true].Perm [true,false] ∧
      teamRun step [false,true] false ≠
        teamRun step [true,false] false := by
  exact ⟨List.Perm.swap _ _ [], by decide⟩

/-!
# 61. Interleaving two streams

Ada and Cy each have a sequence of dependent jobs. Ada first constructs a path library and then derives its elimination rules. Cy builds sample graphs from a separate interface and then checks their vertex counts. A scheduler may be free to alternate work between streams while preserving the order inside each. A certificate listing every adjacent exchange could be much larger than the schedule it justifies.

We can instead record the origin of each successive job. A weave of two lists begins with the next job in the first list or the next job in the second list. Continue on the remaining inputs until both lists are empty. Repeated labels are permitted. The constructors distinguish the two possible origins in an inductive argument. To recover a schedule of origins at run time, store a separate list of choices, since TeamWeave is a proposition.

## A recursive certificate
-/

inductive TeamWeave : List J → List J → List J → Prop
  | empty : TeamWeave [] [] []
  | left {u v w} (a) :
      TeamWeave u v w → TeamWeave (a :: u) v (a :: w)
  | right {u v w} (b) :
      TeamWeave u v w → TeamWeave u (b :: v) (b :: w)

/-!
**Lemma 61.1 · Conservation of work.** The length of any weave is the sum of the two input lengths.

**Proof.** Induct on the certificate. At the empty weave all lengths vanish. Each extension adds one to the output and to just one of the inputs. Substitute the induction hypothesis and use addition of natural numbers. This calculation checks multiplicity in aggregate. The recursive definition carries the additional order information needed for evaluation.
-/

theorem teamLength {u v w : List J} (h : TeamWeave u v w) :
    w.length = u.length + v.length := by
  induction h with
  | empty => rfl
  | left _ _ ih => simp only [List.length_cons]; omega
  | right _ _ ih => simp only [List.length_cons]; omega

/-!
**Lemma 61.2 · Sliding one job past a list.** If b commutes with every job a in u, running u after b gives the same result as running b after u, at every input.

**Proof.** Induct on u, varying the input. For an empty list each calculation executes b alone. At the first job a use the commutation law to move b just past a. Now apply the shorter sliding law at the state after a. Membership of each later job in the original list supplies the remaining hypotheses.
-/

theorem teamSlide (step : J → S → S) (u : List J) (b : J)
    (h : ∀ a ∈ u, ∀ x, step b (step a x) = step a (step b x))
    (x : S) :
    teamRun step u (step b x) = step b (teamRun step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [teamRun]
    rw [← h a (by simp)]
    exact ih (fun j hj => h j (by simp [hj])) (step a x)

/-!
## Reducing to a serial run

**Theorem 61.3 · All weaves agree.** Suppose each job in u commutes at every input with each job in v. Evaluating any weave w gives the result of first executing the whole of u and then the whole of v.

**Proof.** Induct on the weave, keeping the state arbitrary. At the empty weave the state stays fixed. If the first job came from u, execute it and invoke induction. The remaining jobs of the first stream inherit the cross-stream commutations. If the first job came from v, call it b. Induction on the remaining weave puts u first after b, followed by the rest of v. Slide b across u by the preceding lemma. It now sits exactly at the beginning of its own stream, as required.

The second induction case explains the strength of the assumption. We have to slide the head job of the second stream past every job left in the first. Commutation within either stream is irrelevant to the proof.
-/

theorem teamSerial (step : J → S → S) {u v w : List J}
    (h : TeamWeave u v w)
    (cross : ∀ a ∈ u, ∀ b ∈ v, ∀ x,
      step b (step a x) = step a (step b x))
    (x : S) :
    teamRun step w x = teamRun step v (teamRun step u x) := by
  induction h generalizing x with
  | empty => rfl
  | left a _ ih =>
    exact ih (fun j hj => cross j (by simp [hj])) (step a x)
  | @right u v w b _ ih =>
    have slide := teamSlide step u b
      (fun a ha => cross a ha b (by simp)) x
    simp only [teamRun]
    rw [ih (fun a ha j hj => cross a ha j (by simp [hj])), slide]

/-!
**Exercise 61.4 · Same stream, different witnesses.** Suppose w and z are two weaves of the same u and v under the cross-stream hypothesis. Prove equality of their actions as functions. The two certificates may choose completely different origins for equal labels. Avoid comparing the certificates.

**Solution.** Fix the initial state and use the serial run as a common intermediate value. Apply the theorem to w. Reverse its application to z and compose. The resulting equality holds at every input, so function extensionality identifies the two actions. No cancellation of jobs is involved, and overwriting the state is entirely compatible with the argument.
-/

theorem teamAnyWeave (step : J → S → S) {u v w z : List J}
    (h : TeamWeave u v w) (g : TeamWeave u v z)
    (cross : ∀ a ∈ u, ∀ b ∈ v, ∀ x,
      step b (step a x) = step a (step b x)) :
    teamRun step w = teamRun step z := by
  funext x
  exact (teamSerial step h cross x).trans
    (teamSerial step g cross x).symm

end

/-!
An actual concurrent implementation may interrupt a single job between reading a key and publishing an answer. A weave of whole jobs describes that implementation only after one establishes that the observable execution can be represented by such a list. Without this additional argument the theorem applies to the abstract scheduler alone.
-/

/-!
# 62. Which claims survive an extension?

Having established that two ledgers can be joined, we still owe the authors a logical justification for carrying proofs across the join. A proof may mention the presence of a definition, the absence of an alternative definition, or a global uniqueness condition. The order of extension preserves some of these assertions automatically. We will characterize those that it preserves.

A claim is a predicate on the whole environment. A claim is persistent when, given any extension, truth in the smaller environment implies truth in the larger one. The choice of extension relation is part of this definition. Here we return to the positive extension of Chapter 51. A patch that retracts an existing declaration can move outside this relation.

## Building claims from observations
-/

section

variable {K A : Type}

def TeamPersistent (p : TeamEnv K A → Prop) : Prop :=
  ∀ e f, TeamExtends e f → p e → p f

/-!
**Lemma 62.1 · Positive reports persist.** For any fixed key k and record a, the claim that k holds a is persistent.

**Proof.** Given an extension and the report in the smaller ledger, apply the extension directly to the chosen key, record and evidence. We are using the defining elimination rule of extension. The same reasoning also works when a stands for a fully explicit signature backed by a separate certificate.
-/

theorem teamReport (k : K) (a : A) :
    TeamPersistent (fun e => e k = some a) := by
  intro e f ext h
  exact ext k a h

/-!
**Proposition 62.2 · A changing witness set.** Let p assign a persistent claim to each index in a fixed type I. Both the universal and existential quantifications of these claims over I are persistent.

**Proof.** For a universal claim, choose any index in the target and apply persistence at that index to the original universal proof specialized to it. For an existential claim retain the original witness and transport its evidence by persistence. The set of successful witnesses may grow. A requirement that there be exactly one successful witness would require an additional argument.
-/

theorem teamQuantify {I : Type} (p : I → TeamEnv K A → Prop)
    (h : ∀ i, TeamPersistent (p i)) :
    TeamPersistent (fun e => ∀ i, p i e) ∧
      TeamPersistent (fun e => ∃ i, p i e) := by
  constructor
  · exact fun e f ext all i => h i e f ext (all i)
  · rintro e f ext ⟨i, hi⟩
    exact ⟨i, h i e f ext hi⟩

/-!
## Recovering the whole class

Can every persistent claim be reconstructed from reports? To obtain an exact answer we allow an arbitrary collection of possible witnesses. Each witness is an entire smaller ledger. Its test is the conjunction of all its positive reports. The claim asks whether at least one satisfactory witness passes its test.

**Theorem 62.3 · Representation by witnesses.** A claim p is persistent exactly when, for every environment e, truth of p at e is equivalent to existence of a ledger d satisfying p that extends to e.

**Proof.** Assume persistence. From a proof at e take e itself as witness using reflexivity. Given a witness d and an extension, transport the proof from d to e by persistence. For the converse suppose e extends to f and p holds at e. In the proposed representation of p at f choose e as witness. The supplied proof and extension meet both conditions.

This representation does not bound the size of d. Even when a development can inspect an environment one key at a time, a mathematical specification might quantify over every key. A finite collection of reports supporting a claim would provide stronger information than persistence alone.
-/

theorem teamWitnesses (p : TeamEnv K A → Prop) :
    TeamPersistent p ↔
      ∀ e, p e ↔ ∃ d, p d ∧ TeamExtends d e := by
  constructor
  · intro h e
    constructor
    · exact fun pe => ⟨e, pe, (teamOrder e e e).1⟩
    · rintro ⟨d, pd, de⟩
      exact h d e de pd
  · intro h e f ef pe
    exact (h f).mpr ⟨e, pe, ef⟩

/-!
**Exercise 62.4 · The last empty slot.** Show that absence at a specified key need not persist. Then show that persistence of an antecedent and of a consequent need not imply persistence of their implication. Use one key with one possible record.

**Solution.** The empty ledger extends to the occupied ledger because it makes no positive reports. The sole key starts vacant and ends occupied. For the implication take the antecedent to be presence of the record and the consequent to be false. Presence persists by the first lemma and a proof of false carries across unchanged. Their implication holds on the empty ledger because its antecedent is impossible. In the filled ledger it yields false from an actual report.
-/

theorem teamNegative :
    let p := fun e : TeamEnv Unit Unit => e () = some ()
    let q := fun _ : TeamEnv Unit Unit => False
    (¬ TeamPersistent (fun e : TeamEnv Unit Unit => e () = none)) ∧
      TeamPersistent p ∧ TeamPersistent q ∧
      ¬ TeamPersistent (fun e => p e → q e) := by
  intro p q
  let e : TeamEnv Unit Unit := fun _ => none
  let f : TeamEnv Unit Unit := fun _ => some ()
  have ef : TeamExtends e f := by
    intro k a h
    cases h
  refine ⟨?_, teamReport () (), fun _ _ _ h => h, ?_⟩
  · intro h
    have bad : some () = none := h e f ef rfl
    contradiction
  · intro h
    exact h e f ef (fun h => by cases h) rfl

end

/-!
For the compatibility layer this distinction suggests a practical split. Certify a positive capability where possible. When a proof genuinely needs exclusion, state that exclusion as a separate obligation for the final release. This leads us to the problem of linking proofs with explicit outstanding hypotheses.

# 63. Linking conditional results

Ben can derive an equivalence relation on vertices once he has the three laws of paths. He would like to work before Ada has chosen an implementation of paths. They can divide their work by agreeing on a type of possible mathematical situations and formulating both the path laws and the desired client theorem as predicates on this type.

Call a situation a world. For example, a world could consist of a vertex type with a relation on it and a proposed reachability predicate. In another application a world could simply be a ledger. A fragment from P to Q is evidence that in every world satisfying its requirements P, its guarantee Q holds. The universal quantifier is essential. Two fragments proved for different individual worlds would have no general reason to fit.

## Proofs with a common parameter
-/

section

variable {W : Type} {P Q R T : W → Prop}

def TeamLink (p q : W → Prop) : Prop := ∀ w, p w → q w

def teamAnd (p q : W → Prop) : W → Prop :=
  fun w => p w ∧ q w

/-!
**Lemma 63.1 · Direct linking.** A fragment from P to Q and a fragment from Q to R yield a fragment from P to R.

**Proof.** Fix a single world and an input certificate for P in that world. Specialize the first fragment to produce Q. Specialize the second fragment at exactly the same world and feed it the newly obtained certificate. This is ordinary composition of functions with an extra parameter that the two applications share.
-/

theorem teamLinkCut (a : TeamLink P Q) (b : TeamLink Q R) :
    TeamLink P R := by
  intro w hp
  exact b w (a w hp)

/-!
**Proposition 63.2 · Joint evidence.** A fragment from P to the conjunction of Q and R exists exactly when both component fragments exist.

**Proof.** Project the output of the combined fragment onto its first and second components, using the same input hypothesis in both cases. Conversely specialize both fragments at the given world and apply both to the same input. Pair their results. We have duplicated access to a mathematical proof. This reasoning would require care if the input represented a resource consumed by an operation.
-/

theorem teamJoint :
    TeamLink P (teamAnd Q R) ↔ TeamLink P Q ∧ TeamLink P R := by
  constructor
  · intro h
    exact ⟨fun w p => (h w p).1, fun w p => (h w p).2⟩
  · rintro ⟨a, b⟩ w p
    exact ⟨a w p, b w p⟩

/-!
## Residual requirements

A more typical client asks for Q and an extra condition R that the supplier never intended to establish. For example, the supplier may build reflexive and transitive reachability for every directed graph, while the client also needs each edge to be reversible. The interface should reveal this extra assumption.

**Theorem 63.3 · Partial discharge.** Suppose the supplier gives Q under P, and the client gives T under Q together with R. Their composite gives T under P together with R.

**Proof.** Decompose the input into P and R. Use the supplier only on P. Pair its output with the untouched proof of R. This pair meets the client's requirement. We supply the original R directly, so the proof imposes no requirement on the supplier to mention it.
-/

theorem teamResidual (a : TeamLink P Q)
    (b : TeamLink (teamAnd Q R) T) :
    TeamLink (teamAnd P R) T := by
  intro w h
  exact b w ⟨a w h.1, h.2⟩

/-!
**Exercise 63.4 · A changed contract.** A release used to require P and guarantee Q. Its replacement requires R and guarantees T. Suppose P implies R and T implies Q uniformly over the worlds. Construct a fragment meeting the old contract from the replacement. Which comparison changes direction when you read both contracts from left to right?

**Solution.** An old caller provides P, so convert that evidence into R before calling the replacement. Convert the resulting T back to Q for the caller. The input translation goes from old to new and the output translation from new to old. This is the variance rule for a function argument and its result. A translation demanding R from the old caller without justification would break the contract.
-/

theorem teamReplace (input : TeamLink P R) (output : TeamLink T Q)
    (new : TeamLink R T) : TeamLink P Q := by
  exact teamLinkCut input (teamLinkCut new output)

/-!
**Counterexample 63.5 · A vacuous supplier.** A proof of the contract from P to Q need not give a single world satisfying Q, even if the type of worlds has an element.

**Proof.** Take the one-element type and let both requirements and guarantees be impossible. The fragment can return the proof it receives. No world can supply evidence of the guarantee. Thus a green build for a conditional theorem must be accompanied by an account of how its assumptions are to be realized.
-/

theorem teamVacuous :
    ∃ p q : Unit → Prop, TeamLink p q ∧ ¬ ∃ w, q w := by
  refine ⟨fun _ => False, fun _ => False, fun _ h => h, ?_⟩
  rintro ⟨w, h⟩
  exact h

end

/-!
A useful integration test presents the supplier and the client with the same concrete instance of the world. This can expose mismatched parameters and vacuous requirements early. To distinguish such a test from a proof of the general contract, keep the instance argument visible at the application site.
-/

/-!
# 64. A cycle of promises

Ada has reduced reversal to a lemma about concatenation. Ben has proved that very lemma using reversal. Both have perfectly good conditional results. Each requirement appears in the list of exports of the other contributor. What have they actually proved about the path library?

Let P and Q denote the two outstanding claims. We can link their fragments to give P from P and Q from Q. This replaces a circle of two promises by two circles of length one. To get mathematical content out of the work one needs some way to begin. In a proof by mutual induction the point of entry is often hidden in the choice of indices.

## Closing a cycle at a fixed index
-/

section

variable {W : Type} {P Q : W → Prop}

/-!
**Counterexample 64.1 · Mutual supply.** It is possible to have links from P to Q and from Q to P, to have a world in which both claims hold, and still to have a world in which neither holds.

**Proof.** Use Boolean worlds. Let P assert that the world is true, and Q that it differs from false. At true both assertions hold. At false both fail. The links are verified by splitting on the world. Here both conditional results even have usable instances. The problem lies in the proposed inference from their existence to a proof covering every world.
-/

theorem teamMutual :
    ∃ p q : Bool → Prop, TeamLink p q ∧ TeamLink q p ∧
      (p true ∧ q true) ∧ (¬ p false ∧ ¬ q false) := by
  refine ⟨fun w => w = true, fun w => w ≠ false, ?_, ?_, ?_, ?_⟩
  · intro w
    cases w <;> simp
  · intro w
    cases w <;> simp
  · exact ⟨rfl, by decide⟩
  · exact ⟨by decide, fun h => h rfl⟩

/-!
**Lemma 64.2 · A point of entry.** In the presence of both links, evidence of either claim at a world w suffices to prove both claims there.

**Proof.** Eliminate the disjunction. From P keep its proof and use the link to Q to fill the second component. From Q fill the first component using its link to P and keep the original proof for the second. In particular the release manager can accept different entry arguments for different worlds.
-/

theorem teamEntry (pq : TeamLink P Q) (qp : TeamLink Q P)
    (w : W) (h : P w ∨ Q w) : P w ∧ Q w := by
  cases h with
  | inl p => exact ⟨p, pq w p⟩
  | inr q => exact ⟨qp w q, q⟩

/-!
## Moving one edge down a level

Index the claims by a natural number n. For example, P n might be the ability to reverse paths of length at most n and Q n an auxiliary endpoint calculation for such paths. Suppose Q n follows from P n at the same level. Ask instead whether the argument for P at the next level can be arranged to require only Q at the preceding level. If it can, we have a useful asymmetry.

**Theorem 64.3 · One delayed requirement.** Let p and q be families of claims on worlds indexed by natural numbers. Assume p at zero in every world, a link from p n to q n for each n, and a link from q n to p at the next level. Then at each level and world both claims hold.

**Proof.** Fix the world. At level zero obtain p from the initial evidence and use the same-level link for q. For the inductive step extract the preceding q, pass through the delayed link to obtain the new p, then use the same-level link to obtain the new q. Each use of a hypothesis now has a specific source earlier in the proof.
-/

theorem teamGuarded (p q : Nat → W → Prop) (base : ∀ w, p 0 w)
    (same : ∀ n, TeamLink (p n) (q n))
    (later : ∀ n, TeamLink (q n) (p (n + 1)))
    (n : Nat) (w : W) : p n w ∧ q n w := by
  induction n with
  | zero => exact ⟨base w, same 0 w (base w)⟩
  | succ n ih =>
    have hp := later n w ih.2
    exact ⟨hp, same (n + 1) w hp⟩

/-!
**Exercise 64.4 · A bounded requirement.** Replace the delayed link by a rule allowing p n to depend on q m for every m strictly below n. Keep the same-level link. Prove p and q at every level without a separate base hypothesis. Where has the base case gone?

**Solution.** Use strong induction on n at a fixed world. To supply the bounded requirement, choose any smaller m. The second component of the induction hypothesis at m gives q m. The rule produces p n and the same-level link gives q n. At zero the bounded requirement asks for a family indexed by impossible inequalities. The rule applied to that empty family must already produce p at zero. Thus the base proof is included in the demand on the rule.
-/

theorem teamBounded (p q : Nat → W → Prop)
    (same : ∀ n, TeamLink (p n) (q n))
    (lower : ∀ n w, (∀ m, m < n → q m w) → p n w)
    (n : Nat) (w : W) : p n w ∧ q n w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hp := lower n w (fun m hm => (ih m hm).2)
    exact ⟨hp, same n w hp⟩

end

/-!
When two proof files import each other's conclusions, a useful design meeting is to write the proposed lower-level statements on paper and annotate each invocation with the length it requires. If the inequalities work out, the authors can agree on the two rule types and let a small linking argument own the induction. This preserves a meaningful division of labor.

# 65. What did the reviewers cover?

The release has four kinds of obligations. Each exported declaration must type check. Each interface must match the agreed mathematical specification. Examples must exercise the exported interfaces. Finally, every conditional theorem used in the release must have its assumptions accounted for. A single declaration may therefore contribute several distinct items to the review list.

Let I index the obligations and J index the reviewers. An assignment is a relation assigning reviewer j to obligation i. A local report from j establishes every claim assigned to j. Coverage means each obligation has at least one assigned reviewer. We will derive a precise characterization of coverage by testing the proposed inference from local reports to a global report.

## The logic of coverage
-/

section

variable {I J : Type}

def TeamCovers (a : J → I → Prop) : Prop := ∀ i, ∃ j, a j i

def TeamReports (a : J → I → Prop) (p : I → Prop) : Prop :=
  ∀ j i, a j i → p i

/-!
**Lemma 65.1 · Collecting reports.** If the assignment covers all obligations and each reviewer establishes their assigned claims, every claim holds.

**Proof.** Given an obligation i, obtain a reviewer j and an assignment witness from coverage. The report from j applied to i and that witness supplies the required evidence. The reviewer selected at one obligation plays no role at any other, so there is no need to choose a global assignment function.
-/

theorem teamCollect {a : J → I → Prop} {p : I → Prop}
    (cover : TeamCovers a) (reports : TeamReports a p) :
    ∀ i, p i := by
  intro i
  obtain ⟨j, h⟩ := cover i
  exact reports j i h

/-!
**Theorem 65.2 · A universal test.** Coverage holds if and only if for every family of claims the local reports suffice to establish all claims.

**Proof.** Coverage gives the proposed inference by the lemma. In the other direction choose a special family. At i the claim is that some reviewer was assigned to i. Each local report is immediate because a reviewer can present their own assignment. Running the proposed inference on these reports produces exactly coverage. This argument works constructively even for an infinite collection of obligations.
-/

theorem teamCompleteReview (a : J → I → Prop) :
    TeamCovers a ↔ ∀ p, TeamReports a p → ∀ i, p i := by
  constructor
  · exact fun cover _ reports => teamCollect cover reports
  · intro h
    exact h (fun i => ∃ j, a j i) (fun j _ hij => ⟨j, hij⟩)

/-!
A green report for one collection of claims is compatible with gaps in the assignment. Even an unreviewed claim might happen to be true. The universal quantifier in this theorem expresses that the assignment, considered by itself, warrants the inference for all possible contents.

## Review against a revision

Assume reports refer to the initial ledger e. Which can we transport to f? Each obligation may specify a set of relevant keys. A locality proof for i establishes that agreement on those keys transfers validity of that particular claim. We need both the locality proof and evidence of agreement for the final revision.

**Proposition 65.3 · Transporting reviewed claims.** Let a cover all obligations and let reports establish each assigned claim at e. For each i suppose its validity transfers along agreement on its relevant keys. If e and f agree on every such set, then every claim holds at f.

**Proof.** Apply the collection lemma to the claims evaluated at e. At i use the locality proof for that obligation with e and f, feeding it the corresponding agreement and the old proof. This proof preserves the dependence of the relevant keys on i throughout. Keeping the sets separate lets the reviewer recheck a single claim using only its own keys, even when agreement fails elsewhere.
-/

theorem teamTransferReview {K A : Type} (a : J → I → Prop)
    (p : I → TeamEnv K A → Prop) (s : I → K → Prop)
    (e f : TeamEnv K A) (cover : TeamCovers a)
    (reports : TeamReports a (fun i => p i e))
    (locality : ∀ i u v, TeamAgree (s i) u v → p i u → p i v)
    (same : ∀ i, TeamAgree (s i) e f) : ∀ i, p i f := by
  intro i
  exact locality i e f (same i) (teamCollect cover reports i)

/-!
**Exercise 65.4 · Coverage with one absence.** Suppose every obligation has two distinct assigned reviewers. Show that removing any one reviewer from the assignment still leaves coverage. Explain why counting assignments without checking distinctness would be a mistake.

**Solution.** Fix the missing reviewer and an obligation. Obtain the pair of reviewers. If the first is absent then the second must be different from the missing reviewer and remains available. If the first differs from the missing reviewer, use the first. A duplicated report from a single person cannot supply the inequality needed in the first case. The argument below uses classical case distinction on equality, so no implementation of an equality test on people is required.
-/

theorem teamRobust (a : J → I → Prop)
    (two : ∀ i, ∃ j k, a j i ∧ a k i ∧ j ≠ k) (missing : J) :
    TeamCovers (fun j i => a j i ∧ j ≠ missing) := by
  intro i
  obtain ⟨j, k, hj, hk, ne⟩ := two i
  by_cases h : j = missing
  · exact ⟨k, hk, fun e => ne (h.trans e.symm)⟩
  · exact ⟨j, hj, h⟩

end

/-!
These results concern evidence supplied to the linking argument. They cannot turn a signature on a review form into a proof of mathematical correctness. If the reports merely attest that a checklist was followed, the collected conclusion has exactly that meaning. An audit should preserve this distinction in the type of each claim.
-/

/-!
# 66. Shipping the paths library

Return to the task that opened this part of the book. The authors want to export a relation of belonging to the same connected component. They agree that the graph is undirected and that reachability means the existence of a finite walk. A walk may revisit vertices. We allow the walk of length zero, so every vertex reaches itself, including an isolated one.

Here is a division of the mathematical work. Ada supplies finite walks and concatenation for a general relation. Ben supplies a proof of reversal under symmetry. Cy writes the final contract directly in terms of reachability. The integration argument must preserve the graph parameter throughout. A symmetry proof for one edge relation will do nothing for walks over a different relation.

## Ada's implementation

Let V be the type of vertices. A world in this example is an edge relation r on V. The walk relation is inductive. Either stay at the starting vertex or take an edge and continue by a shorter walk. The recursion is on finite evidence, so we can dispense with finiteness of V.
-/

section

variable {V : Type} {r : V → V → Prop} {x y z : V}

inductive TeamWalk (r : V → V → Prop) : V → V → Prop
  | stay (a) : TeamWalk r a a
  | next {a b c} : r a b → TeamWalk r b c → TeamWalk r a c

/-!
**Lemma 66.1 · Concatenation.** A walk from x to y and a walk from y to z yield a walk from x to z over the same edge relation.

**Proof.** Induct on the first walk. If it stays at one vertex the second walk has the required endpoints. In the edge case join the remaining walk to the second one by induction and prepend the original first edge. This decomposition agrees with the constructor that exposes the beginning of a walk.
-/

theorem teamAppend (a : TeamWalk r x y) (b : TeamWalk r y z) :
    TeamWalk r x z := by
  induction a with
  | stay => exact b
  | next edge _ ih => exact .next edge (ih b)

/-!
## Ben's proof

The reversal of a walk beginning with an edge must end with the reversed edge. The inductive constructor places edges at the beginning. This mismatch explains why concatenation is a helpful intermediate interface.

**Theorem 66.2 · Reversal.** Assume every edge of r can be traversed in the opposite direction. Every walk from x to y then gives a walk from y to x.

**Proof.** Induct on the given walk. Reverse a stationary walk by staying at the same vertex. For the other constructor write the first edge as a to b and let c be the destination. The remaining walk from b to c reverses by induction to a walk from c to b. Construct a one-edge walk from b to a using symmetry followed by a stationary walk. Concatenation now joins the two pieces at b.
-/

theorem teamReverse (sym : ∀ a b, r a b → r b a)
    (h : TeamWalk r x y) : TeamWalk r y x := by
  induction h with
  | stay a => exact .stay a
  | next edge _ ih =>
    exact teamAppend ih (.next (sym _ _ edge) (.stay _))

/-!
## Cy's contract

The desired output is evidence that reachability is an equivalence relation. To expose the work split in the type, first collect reflexivity and transitivity into a claim called Basic. A separate claim asks for reversible edges. The client can then request both conditions explicitly and leave their discharge to the integration argument.
-/

def TeamBasic (s : V → V → Prop) : Prop :=
  (∀ a, TeamWalk s a a) ∧
    ∀ a b c, TeamWalk s a b → TeamWalk s b c → TeamWalk s a c

def TeamUndirected (s : V → V → Prop) : Prop :=
  ∀ a b, s a b → s b a

def TeamComponent (s : V → V → Prop) : Prop :=
  Equivalence (TeamWalk s)

/-!
**Proposition 66.3 · The client fragment.** Basic together with reversible edges implies the component contract in every world on V.

**Proof.** Project the stationary walks and concatenation law from Basic. Supply them to the reflexive and transitive fields of the equivalence record. For its symmetric field specialize Ben's proof to this very world and pass the supplied edge law. The client has no need to inspect individual walk constructors.
-/

theorem teamClient :
    TeamLink (teamAnd (@TeamBasic V) TeamUndirected)
      TeamComponent := by
  intro s h
  exact ⟨h.1.1, fun walk => teamReverse h.2 walk,
    fun u v => h.1.2 _ _ _ u v⟩

/-!
**Theorem 66.4 · Released interface.** The component contract holds in every undirected world on V.

**Proof.** Construct a supplier giving Basic in any undirected world. Its proof actually ignores the edge assumption. Stationary walks and Ada's lemma suffice. Pair this supplier with the identity link carrying the edge assumption itself. Direct linking with the client now discharges the last internal dependency. The remaining external hypothesis appears in the type of the published theorem.
-/

theorem teamRelease :
    TeamLink (@TeamUndirected V) TeamComponent := by
  have supply : TeamLink (@TeamUndirected V) TeamBasic := by
    intro s _
    exact ⟨TeamWalk.stay, fun _ _ _ u v => teamAppend u v⟩
  have pair : TeamLink (@TeamUndirected V)
      (teamAnd TeamBasic TeamUndirected) :=
    teamJoint.mpr ⟨supply, fun _ h => h⟩
  exact teamLinkCut pair teamClient

/-!
**Exercise 66.5 · An integration test that should fail.** Consider two Boolean vertices with only the edge from false to true. Disprove the component contract in this world. Why is it insufficient to exhibit a single edge without a reverse edge in a larger graph?

**Solution.** There is a walk from false to true consisting of the given edge. Symmetry of reachability would yield a walk from true to false. It cannot be stationary because its endpoints differ. Its first edge would have to start at true, contradicting the edge definition. In a larger graph a reverse walk might use several edges. It is the absence of every reverse walk that obstructs the contract here.
-/

theorem teamDirected :
    ¬ TeamComponent (fun a b : Bool => a = false ∧ b = true) := by
  intro h
  have back := h.symm
    (show TeamWalk (fun a b : Bool => a = false ∧ b = true)
      false true from .next ⟨rfl, rfl⟩ (.stay true))
  cases back with
  | next edge _ => cases edge.1

end

/-!
A useful release note would mention that the exported relation identifies vertices connected by finite walks, permits repeated vertices and requires symmetry of the edge relation for this proof. It would also state that the theorem establishes an equivalence relation. Enumerating the equivalence classes of a finite input graph is a separate computational task. A precise account of what is being delivered is as important to the next contributor as the proof itself.
-/

/-!
# 67. Finding the hidden argument

A colleague reports that two modules prove different answers to the same calculation. The first module imports a scheduler that advances one tick at a time. The second imports a batching routine. In both, the displayed expression says to advance a natural number twice, starting at zero. One module reports two, the other four. How could both proofs be accepted?

A type class can carry mathematical data. A function using the class takes an additional argument, often called a dictionary, and the elaborator tries to supply it. Different dictionaries can give different functions on precisely the same carrier. We will replay the incident in a small laboratory for reasoning about orbits. Then we will examine a subtler case in which two routes give equal answers for every input but a client cannot interchange them by computation.

## A small class

The class below specifies one endomorphism of X. The square brackets in the parameters of diaOrbit ask for instance synthesis. Its result supplies the field used in the recursive step. For a natural number n and a point x, diaOrbit returns the point obtained after n iterations. Two named dictionaries describe competing policies on the natural numbers. Giving such a value a name with def is a convenient way to make it available for explicit use without registering it as a candidate for synthesis. The attribute on these definitions permits the corresponding unfolding at instance transparency. Registration is a separate decision.
-/

section

class DiaStep (X : Type) where
  step : X → X

def diaOrbit {X : Type} [DiaStep X] : Nat → X → X
  | 0, x => x
  | n+1, x => DiaStep.step (diaOrbit n x)

@[instance_reducible]
def diaTick : DiaStep Nat := ⟨fun x => x + 1⟩

@[instance_reducible]
def diaBatch : DiaStep Nat := ⟨fun x => x + 2⟩

/-!
**Lemma 67.1 · Successive runs.** For a fixed dictionary and starting point, a run of m steps followed by one of n steps agrees with a run of m plus n steps.

**Proof.** Induct on the length n of the second run. At zero both expressions reduce to the first run. At a successor, addition on the right and iteration both unfold by one step. Apply the common step function to the induction equality. The dictionary is fixed for both recursive runs.
-/

theorem diaOrbitAdd {X : Type} [s : DiaStep X] (m n : Nat) (x : X) :
    diaOrbit (m + n) x = diaOrbit n (diaOrbit m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg s.step ih

/-!
**Example 67.2 · Single ticks.** Using the tick dictionary, n iterations from x return x plus n.

**Proof.** At zero the starting point is unchanged. At the next iteration one is added to the previous result. Substitution of the induction formula gives x plus n followed by one more, which is x plus the successor of n. In the code an initial at sign exposes implicit parameters so that we can specify the carrier and dictionary.
-/

theorem diaTicks (n x : Nat) : @diaOrbit Nat diaTick n x = x + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => t + 1) ih

/-!
**Example 67.3 · Batches.** For the batching dictionary, n iterations from x return x plus twice n.

**Proof.** At zero both sides reduce to x. At a successor unfold one step, adding two to the previous answer. Substitute the induction formula and use the arithmetic identity that twice the successor is twice the predecessor plus two.
-/

theorem diaBatches (n x : Nat) :
    @diaOrbit Nat diaBatch n x = x + 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change @diaOrbit Nat diaBatch n x + 2 = _
    rw [ih]
    omega

/-!
## Freezing two clients

To reproduce the incident we define a client in each of two anonymous sections. The local instance is eligible for synthesis within its section. Closing the section removes that local registration. The body already elaborated for the client still contains the selected argument. The definitions of the two clients look identical after the equals sign.
-/

section
local instance diaUseTick : DiaStep Nat := diaTick

def diaFirstClient (n x : Nat) := diaOrbit n x

end

section
local instance diaUseBatch : DiaStep Nat := diaBatch

def diaSecondClient (n x : Nat) := diaOrbit n x

end

/-!
**Counterexample 67.4 · Conflicting reports.** The first client returns two for two steps from zero and the second returns four for the same visible arguments.

**Proof.** Reduce both calls. Two applications of adding one give two. Two applications of adding two give four. The computation rules for the chosen dictionaries suffice for each equality. There is no equality between the two underlying functions to turn these reports into a contradiction.
-/

theorem diaReports :
    diaFirstClient 2 0 = 2 ∧ diaSecondClient 2 0 = 4 := by
  exact ⟨rfl, rfl⟩

/-!
**Exercise 67.5 · A repair at the call site.** Leave both clients unchanged. Show that the first client run for twice as many steps simulates the second for every starting point. Would proving Lemma 67.1 separately in both modules have detected the discrepancy?

**Solution.** Apply the tick formula at twice the step count. The result is x plus twice n. The batch formula at n gives the same expression. Compose one equality with the reverse of the other. The successive runs law is valid for every fixed dictionary, including both of these, so it cannot distinguish their rates.
-/

theorem diaSimulate (n x : Nat) :
    diaFirstClient (2 * n) x = diaSecondClient n x := by
  exact (diaTicks (2 * n) x).trans (diaBatches n x).symm

/-!
A practical first diagnostic is to restate a failing comparison with all dictionary arguments explicit. Even before examining search priorities, this reveals whether the two sides use the same mathematical operation. If both rates are legitimate, a durable public signature can expose the rate or supply separate types for the two clocks. A priority setting alone would merely decide which clock the reader gets by default.

# 68. Two paths to a parent

A library for dynamical systems may need two independent refinements of a stepping operation. One proves that the step is injective. Another proves strict progress in an ordered state space. Each refinement can be packaged as a class extending DiaStep. A project combining these refinements may then have two routes from its full configuration to the parent class. Draw the configuration at the top, each refinement halfway down on its own side and the requested parent below. This is the shape called an instance diamond.

**Figure 68 · Two inherited operations.** Starting with the plan, one can extract a stepping operation through either refinement. The type of the answer alone cannot decide whether the two values agree.

It is easy to reason from a diagram as if its two paths must have the same composite. The diagram records only the types of the paths. We shall deliberately build a configuration whose fields are independent. That allows us to test whether the intended equality is enforced by the types or merely expected by clients.

## Refinements with separate parents
-/

class DiaFaithful (X : Type) extends DiaStep X where
  inj : ∀ a b, step a = step b → a = b

class DiaGrowing (X : Type) [LT X] extends DiaStep X where
  grow : ∀ a, a < step a

structure DiaPlan (X : Type) [LT X] where
  left : DiaFaithful X
  right : DiaGrowing X

@[instance_reducible]
def diaLeftPath {X : Type} [LT X] (p : DiaPlan X) : DiaStep X :=
  p.left.toDiaStep

@[instance_reducible]
def diaRightPath {X : Type} [LT X] (p : DiaPlan X) : DiaStep X :=
  p.right.toDiaStep

/-!
The fields toDiaStep are parent projections generated by the two extensions. In this experiment the projections from the plan itself are ordinary record fields. We can inspect the two routes explicitly and control which candidates we register locally. This design keeps the diagnostic independent of unrelated registrations in a larger project.

**Lemma 68.1 · What each side guarantees.** In every plan, the left step is injective and each right step takes a point strictly above itself.

**Proof.** Read the injectivity proof from the left refinement and the progress proof from the right refinement. The step mentioned by each proof reduces to the corresponding parent projection. Neither projection includes evidence about the other path.
-/

theorem diaSeparate {X : Type} [LT X] (p : DiaPlan X) :
    (∀ a b, (diaLeftPath p).step a = (diaLeftPath p).step b →
      a = b) ∧ (∀ a, a < (diaRightPath p).step a) := by
  exact ⟨p.left.inj, p.right.grow⟩

/-!
**Example 68.2 · Valid fields on incompatible clocks.** The tick operation is injective and batching gives strict progress on natural numbers.

**Proof.** Equality after adding one to two numbers permits cancellation of the common summand. For progress, adding two to a natural number always produces a larger one. Both statements are elementary inequalities and equalities of natural numbers.
-/

theorem diaClockLaws :
    (∀ a b, diaTick.step a = diaTick.step b → a = b) ∧
      (∀ a, a < diaBatch.step a) := by
  constructor
  · intro a b h
    change a + 1 = b + 1 at h
    omega
  · intro a
    change a < a + 2
    omega

/-!
Use these laws to instantiate the plan. Its left refinement carries single ticks and its right refinement carries batches. The type checker has accepted all the information our configuration asked for.
-/

def diaSplit : DiaPlan Nat where
  left := { toDiaStep := diaTick, inj := diaClockLaws.1 }
  right := { toDiaStep := diaBatch, grow := diaClockLaws.2 }

/-!
**Counterexample 68.3 · A diamond that does not commute.** The two parent projections of the split plan are unequal.

**Proof.** Apply both dictionaries to zero via their step fields. Equality of dictionaries would imply equality of the resulting one and two. The two numerals are distinct.
-/

theorem diaMismatch : diaLeftPath diaSplit ≠ diaRightPath diaSplit := by
  intro h
  have bad := congrArg (fun s : DiaStep Nat => s.step 0) h
  exact (by decide : (1 : Nat) ≠ 2) bad

/-!
## A controlled priority experiment

Give both candidate dictionaries local registrations, with the left candidate at higher priority. For a second request reverse their priorities in a fresh section. The two requests have identical expected type. Each definition of the chosen dictionary freezes the outcome so that we can compare it with the named routes after the registrations have expired.
-/

section
local instance (priority := 1100) diaPreferL : DiaStep Nat :=
  diaLeftPath diaSplit
local instance (priority := 900) diaAllowR : DiaStep Nat :=
  diaRightPath diaSplit

@[instance_reducible]
def diaPickL : DiaStep Nat := inferInstance

end

section
local instance (priority := 900) diaAllowL : DiaStep Nat :=
  diaLeftPath diaSplit
local instance (priority := 1100) diaPreferR : DiaStep Nat :=
  diaRightPath diaSplit

@[instance_reducible]
def diaPickR : DiaStep Nat := inferInstance

end

/-!
**Exercise 68.4 · What did priority establish?** Identify both selected dictionaries by computation and show that changing the priority changed the selected mathematical operation. Does the first priority ordering imply a theorem that the left path is canonical?

**Solution.** Both selected dictionaries reduce to the corresponding higher priority candidate. The two choices are therefore unequal by the preceding counterexample. This experiment establishes which choices the elaborator made in these two environments. It supplies no mathematical characterization singling out one of the paths as canonical.
-/

theorem diaPriorities :
    diaPickL = diaLeftPath diaSplit ∧
    diaPickR = diaRightPath diaSplit ∧ diaPickL ≠ diaPickR := by
  exact ⟨rfl, rfl, diaMismatch⟩

/-!
When the refinements were intended to describe one clock, the fault was already present before synthesis. The record type could represent a pair of clocks. Repairing the type will give us a stronger guarantee than arranging every import so that one candidate always wins. First we examine a more forgiving configuration in which evaluation at each point agrees mathematically.
-/

/-!
# 69. Agreement that needs a proof

The team resolves that both clocks should advance by one. The left component keeps the function adding one on the right. A contributor to the right component implements it by adding one on the left. For natural numbers the two results are equal by commutativity. Is every client now able to use the two paths interchangeably?

To answer, distinguish two questions. Will a check of equality succeed by computation with an arbitrary variable as input? Can we provide a term proving equality? For natural number addition here, computation follows recursion on the second argument. Adding one on the right reduces even when the first argument is unknown. With an unknown second argument, the recursion cannot inspect its constructor. A theorem about addition can bridge the difference.

## A diagnostic with an open term
-/

@[instance_reducible]
def diaOther : DiaStep Nat := ⟨fun x => 1 + x⟩

/-!
**Lemma 69.1 · Pointwise agreement.** The two ways of adding one agree at every natural number.

**Proof.** Apply commutativity of natural number addition to x and one. The diagnostic line of the proof first checks that a direct attempt at reflexivity fails at this open input. That check records a fact about the behavior of this tactic in the pinned environment. The mathematical proof is the application of commutativity.
-/

theorem diaPointwise (x : Nat) : diaTick.step x = diaOther.step x := by
  fail_if_success rfl
  exact Nat.add_comm x 1

/-!
A check such as fail_if_success can be useful in a reproducible example where a particular elaboration distinction is being taught. Adding it throughout an ordinary library would make an improvement in computation break otherwise valid proofs. Also, failure of one tactic is no general decision procedure for the absence of definitional equality. Here we can identify exactly the uninspected argument in the recursion.

**Example 69.2 · Why a concrete test passes.** For input five the two steps compute to the same result by reflexivity.

**Proof.** Both additions have a known numeral in the second position, and both compute to six. This is enough for the two expressions to pass a direct equality check. The calculation explains why a finite suite of examples with closed numeral inputs could miss the issue in Lemma 69.1.
-/

theorem diaAtFive : diaTick.step 5 = diaOther.step 5 := by
  rfl

/-!
**Lemma 69.3 · Extensionality of the dictionary.** If two stepping dictionaries agree on every point of their carrier, the dictionaries are equal.

**Proof.** Expose both constructors. The sole fields are functions. Pointwise equality gives equality of functions by function extensionality. Apply the record constructor to this equality.
-/

theorem diaExt {X : Type} (s t : DiaStep X)
    (h : ∀ x, s.step x = t.step x) : s = t := by
  cases s with
  | mk f =>
    cases t with
    | mk g =>
      exact congrArg DiaStep.mk (show f = g from funext h)

/-!
## Reconstructing the plan

The alternative clock makes strict progress because its step equals the ordinary tick. Supply this proof, then use the alternative as the right parent of a revised plan.

**Proposition 69.4 · A legitimate second parent.** Adding one on the left gives strict progress for every natural number.

**Proof.** Rewrite the step as an ordinary tick by the pointwise equality. Every natural number is strictly smaller than its successor.
-/

theorem diaOtherGrows (x : Nat) : x < diaOther.step x := by
  rw [← diaPointwise]
  exact Nat.lt_succ_self x

/-!
The left refinement is reused from the split plan. This small detail permits a genuine comparison of the effects of editing just one branch.
-/

def diaAligned : DiaPlan Nat where
  left := diaSplit.left
  right := { toDiaStep := diaOther, grow := diaOtherGrows }

/-!
**Theorem 69.5 · A commuting diamond.** The left and right parent dictionaries of the revised plan are equal.

**Proof.** By dictionary extensionality it suffices to compare the two fields pointwise. The left field unfolds to the tick and the right field unfolds to the alternative step. Lemma 69.1 supplies the equality.
-/

theorem diaAlignedEq :
    diaLeftPath diaAligned = diaRightPath diaAligned := by
  exact diaExt _ _ diaPointwise

/-!
**Exercise 69.6 · Repairing an orbit proof.** For arbitrary n and x, prove equality of the n step orbits of the two parents in the revised plan. Use one application of equality substitution and no induction on n. Which hypothesis would you export for future clients?

**Solution.** Treat the orbit for fixed n and x as a function of the dictionary. Apply that function to the equality of dictionaries. A single equality at the dictionary level handles every length and, more generally, every ordinary function of the dictionary. Exporting the dictionary equality therefore gives clients a shorter route than exposing only the proof for a single step.
-/

theorem diaAlignedOrbit (n x : Nat) :
    @diaOrbit Nat (diaLeftPath diaAligned) n x =
      @diaOrbit Nat (diaRightPath diaAligned) n x := by
  exact congrArg (fun s : DiaStep Nat => @diaOrbit Nat s n x)
    diaAlignedEq

/-!
This last proof had a fixed result type, the natural numbers. In a dependently typed library the result might live in a type indexed by the selected dictionary. Before writing the equality of two results we must then decide how to compare their types. That issue can raise the cost of an otherwise harmless change of implementation.

# 70. A client with an indexed result

Suppose a worker with counter n receives a fresh array of slots whose length equals the next counter value. A slot index carries a proof that it is smaller than the length. For a clock s its type is Fin applied to the step of s at n. A change of clock now affects a type in the signature of every procedure returning a slot. Even with the aligned plan of Chapter 69, an old index may require a conversion before the new procedure can consume it.

## Transport as part of the interface

Write diaSlot s n for the type of such indices. Equality of clocks supplies a function from the old type to the new one. Define it by equality induction. When the equality is reflexive, the function returns its argument. This is the entire implementation. The important work for a library is to give clients laws that let them simplify chains of conversions.
-/

abbrev diaSlot (s : DiaStep Nat) (n : Nat) := Fin (s.step n)

def diaMove {s t : DiaStep Nat} (h : s = t) (n : Nat)
    (i : diaSlot s n) : diaSlot t n := by
  cases h
  exact i

/-!
**Lemma 70.1 · The index is unchanged.** Converting a slot along an equality of clocks preserves its underlying natural number.

**Proof.** Induct on the clock equality, allowing the target clock to vary. In the reflexive case the conversion returns the original slot. The two projections of the natural number are now identical.
-/

theorem diaMoveVal {s t : DiaStep Nat} (h : s = t)
    (n : Nat) (i : diaSlot s n) : (diaMove h n i).val = i.val := by
  cases h
  rfl

/-!
**Lemma 70.2 · Two migrations.** Given equalities from s to t and from t to u, moving a slot twice agrees with moving it along their composite.

**Proof.** Induct first on the equality from s to t. The middle clock becomes the starting one, with the second equality still available. Induct on that second equality. Both moves and the move along the composite then return the original argument.
-/

theorem diaMoveComp {s t u : DiaStep Nat} (h : s = t) (k : t = u)
    (n : Nat) (i : diaSlot s n) :
    diaMove k n (diaMove h n i) = diaMove (h.trans k) n i := by
  cases h
  cases k
  rfl

/-!
**Proposition 70.3 · No information loss.** Moving a slot along a clock equality and then along its reverse returns the original slot.

**Proof.** Both slots in the claim have the same type, so equality of their numerical values suffices by extensionality for Fin. Apply preservation of the underlying number first to the reverse move and then to the forward move. This proof makes no use of the implementation of transport.
-/

theorem diaMoveBack {s t : DiaStep Nat} (h : s = t)
    (n : Nat) (i : diaSlot s n) :
    diaMove h.symm n (diaMove h n i) = i := by
  apply Fin.ext
  exact (diaMoveVal h.symm n _).trans (diaMoveVal h n i)

/-!
## A commuting diagram with actual data

Any growing clock on the natural numbers provides a slot for the current counter n, since n is strictly below its next value. We can ask whether constructing this slot before migration agrees with constructing it afterwards. The proofs of the two bounds may be quite different. The slot itself is observable through the numerical index.
-/

def diaCurrent (s : DiaStep Nat) (g : ∀ x, x < s.step x)
    (n : Nat) : diaSlot s n := ⟨n, g n⟩

/-!
**Theorem 70.4 · Naturality of the current slot.** Given equal clocks and a proof of growth for each, conversion of the first current slot equals the second current slot at every counter.

**Proof.** After the move both sides are slots for the target clock. Compare their underlying numbers. The move preserves the first number, which is n by construction. The second number is n as well. Extensionality for Fin finishes the comparison without any equation between the two supplied growth arguments.
-/

theorem diaCurrentSquare {s t : DiaStep Nat} (h : s = t)
    (a : ∀ x, x < s.step x) (b : ∀ x, x < t.step x) (n : Nat) :
    diaMove h n (diaCurrent s a n) = diaCurrent t b n := by
  apply Fin.ext
  exact diaMoveVal h n _

/-!
**Exercise 70.5 · A client specific bridge.** A maintainer proposes replacing every occurrence of the clock by the new one in every theorem. Instead, give a conversion for just the slots of the aligned plan and show that a moved slot is uniquely determined by its old numerical value. Which direction of the dictionary equality is needed?

**Solution.** A slot coming from the left component must move along the equality from left to right. A candidate right slot with the old numerical value has the same value as the moved slot by Lemma 70.1. Apply extensionality to get equality. Conversely substituting the moved slot gives value preservation directly. The equivalence exposes a useful way to eliminate the transport in subsequent proofs.
-/

theorem diaBridge (n : Nat) (i : diaSlot (diaLeftPath diaAligned) n)
    (j : diaSlot (diaRightPath diaAligned) n) :
    j = diaMove diaAlignedEq n i ↔ j.val = i.val := by
  constructor
  · rintro rfl
    exact diaMoveVal diaAlignedEq n i
  · intro h
    exact Fin.ext (h.trans (diaMoveVal diaAlignedEq n i).symm)

/-!
A bridge lemma can isolate the change in a few files. But if every dependent client now needs to insert the same bridge, the type of the configuration deserves another look. There is a way to arrange the data so that both parent routes return the same operation by construction.
-/

/-!
# 71. Sharing the data of a hierarchy

The two earlier plans suggest two different repairs. If a project really uses two clocks, keep their identities visible to clients. If there is supposed to be one underlying operation, store it once. Attach both proofs to that field. A path through either refinement then retrieves the same data. This strategy separates a mathematical question about uniqueness of operations from a design question about the representation of an individual operation.

## One parent and two views

We form a new class with one parent. From it we explicitly construct views in the two older refinement classes. The view definitions remain ordinary named functions. There is already a short route from the shared class to its stepping parent, so a user who needs just that parent can use the generated projection. A consumer of an old refinement can ask for a view when needed.
-/

class DiaShared (X : Type) [LT X] extends DiaStep X where
  inj : ∀ a b, step a = step b → a = b
  grow : ∀ a, a < step a

@[instance_reducible]
def diaAsFaithful {X : Type} [LT X] (s : DiaShared X) :
    DiaFaithful X where
  toDiaStep := s.toDiaStep
  inj := s.inj

@[instance_reducible]
def diaAsGrowing {X : Type} [LT X] (s : DiaShared X) :
    DiaGrowing X where
  toDiaStep := s.toDiaStep
  grow := s.grow

def diaViews {X : Type} [LT X] (s : DiaShared X) : DiaPlan X :=
  ⟨diaAsFaithful s, diaAsGrowing s⟩

/-!
**Theorem 71.1 · Agreement by construction.** For every shared configuration, the two parent projections of its views are equal by reflexivity, even with the configuration left as a variable.

**Proof.** Unfold each view just far enough to project its parent. The result in each case is the stepping parent of the same shared configuration. The projectors never inspect the operation itself. Thus both expressions reduce to the identical field of the variable.
-/

theorem diaByConstruction {X : Type} [LT X] (s : DiaShared X) :
    diaLeftPath (diaViews s) = diaRightPath (diaViews s) := by
  rfl

/-!
**Example 71.2 · The conversion disappears.** For a shared natural number clock, every slot obtained via the left view can be returned unchanged as a slot of the right view, with its numerical value preserved.

**Proof.** Both bounds reduce to the same application of the parent step. The input index can therefore serve directly as the witness on the right. Its value agrees with itself by reflexivity.
-/

theorem diaDirectSlot (s : DiaShared Nat) (n : Nat)
    (i : diaSlot (diaLeftPath (diaViews s)) n) :
    ∃ j : diaSlot (diaRightPath (diaViews s)) n, j.val = i.val := by
  exact ⟨i, rfl⟩

/-!
## Migrating an existing configuration

A code base may already contain many values of the old plan type. For each one whose parents have been proved equal, keep the left data and its injectivity proof. The right growth proof refers to the right data and needs one explicit conversion. We place it inside the adapter so that consumers of the new class do not repeat the conversion.
-/

@[instance_reducible]
def diaUpgrade {X : Type} [LT X] (p : DiaPlan X)
    (h : diaLeftPath p = diaRightPath p) : DiaShared X where
  toDiaStep := diaLeftPath p
  inj := p.left.inj
  grow := by
    intro a
    change a < (diaLeftPath p).step a
    rw [h]
    exact p.right.grow a

/-!
**Proposition 71.3 · Compatibility on both branches.** The parent of the upgraded class equals the old left parent and the old right parent.

**Proof.** The adapter stored the left parent, so that equality holds by computation. For the right equality use the compatibility hypothesis given to the adapter. This asymmetry records which route the new implementation chose to preserve by computation.
-/

theorem diaOldParents {X : Type} [LT X] (p : DiaPlan X)
    (h : diaLeftPath p = diaRightPath p) :
    (diaUpgrade p h).toDiaStep = diaLeftPath p ∧
    (diaUpgrade p h).toDiaStep = diaRightPath p := by
  exact ⟨rfl, h⟩

/-!
**Exercise 71.4 · Does the adapter depend on the proof?** If two maintainers supply different proofs of compatibility for the same plan, compare the full shared records returned by the adapter. Can reflexivity settle this question?

**Solution.** The compatibility arguments are proofs of the very same proposition. Lean treats such proofs as definitionally equal. Applying the same adapter to the same plan and these two arguments therefore gives definitionally equal records. Reflexivity suffices. This reasoning cannot replace an equality proof for two different parent operations because those operations are data.
-/

theorem diaProofChoice {X : Type} [LT X] (p : DiaPlan X)
    (h k : diaLeftPath p = diaRightPath p) :
    diaUpgrade p h = diaUpgrade p k := by
  rfl

/-!
## A separate uniqueness question

Within one record the dictionary is now shared. Different records can still carry different operations. To specify the intended natural number clock mathematically, require that the step from each x be the least natural number strictly above x. The growth field already supplies the strict inequality. We need just the upper comparison with every larger number.

**Theorem 71.5 · Characterizing the tick.** If a shared natural number clock takes each point to a value at most every strictly larger point, its parent dictionary equals the ordinary tick.

**Proof.** Compare the two functions at x. The leastness assumption applied to the successor of x bounds the chosen step above by that successor. Strict growth bounds the chosen step below by the same successor, since these are natural numbers. Antisymmetry gives equality at x. Apply dictionary extensionality.
-/

theorem diaLeastTick (s : DiaShared Nat)
    (least : ∀ x y, x < y → s.step x ≤ y) :
    s.toDiaStep = diaTick := by
  apply diaExt
  intro x
  have lo := s.grow x
  have hi := least x (x + 1) (Nat.lt_succ_self x)
  change s.step x = x + 1
  omega

/-!
**Exercise 71.6 · Testing the redesign.** Upgrade the aligned plan and prove that its orbit agrees at every input with the old right orbit. Which piece of the proof would be missing for the split plan?

**Solution.** Use the compatibility theorem for the aligned plan to build the upgraded record. Take the right equality from Proposition 71.3 and apply evaluation of the orbit at the requested length and point. For the split plan there can be no compatibility argument by Counterexample 68.3. The adapter correctly refuses to treat that configuration as one clock.
-/

theorem diaUpgradeOrbit (n x : Nat) :
    @diaOrbit Nat (diaUpgrade diaAligned diaAlignedEq).toDiaStep n x =
      @diaOrbit Nat (diaRightPath diaAligned) n x := by
  exact congrArg (fun s : DiaStep Nat => @diaOrbit Nat s n x)
    (diaOldParents diaAligned diaAlignedEq).2

/-!
For the next hierarchy review, separate three checks. Record the dictionary elaborated for a concrete client in its actual import environment. Compare competing dictionaries mathematically, stating any additional uniqueness hypothesis. Finally try the dependent client on a variable configuration, with the strongest computational behavior the interface promises. The clocks illustrate how these checks can give different answers across successive designs. A proof of the intended mathematical equation and a convenient reduction rule each have a place in the public contract.
-/

end

/-!
# 72. The simplifier as a public interface

A change passes the library's build. The next morning a downstream proof fails on its final line, which simply invokes simp. Yesterday the simplifier left a lookup unchanged until it saw an update at a known key. Today it unfolds every lookup into a conditional expression. The new theorem used to justify this expansion is true. The problem is a change in the form of the goals that thousands of clients see.

This laboratory develops a small public interface for tables. We will choose rules, overlap them deliberately, separate the meaning of a rule from its use in automation, and finally replace a representation. Keep two questions distinct throughout. Which equality can we justify? In which direction and under what conditions should an automatic proof step use it?

## A table with a default answer

Let keys be natural numbers. A total table of values of type A is a function from keys to A. To write value a at key k, form a function which returns a at k and the old answer elsewhere. The table is immutable. A later expression can still use the previous table. For now let the read operation be ordinary function application.
-/

section

variable {A : Type}

def simpLabPut (t : Nat → A) (k : Nat) (a : A) : Nat → A :=
  fun i => if i = k then a else t i

/-!
**Lemma 72.1 · Reading a write.** Reading the key just written returns the new value.

**Proof.** The comparison at key k asks whether k equals itself. Reflexivity selects the first branch. The proof explicitly unfolds the implementation and applies the positive conditional rule.
-/

theorem simpLabHit (t : Nat → A) (k : Nat) (a : A) :
    simpLabPut t k a k = a := by
  unfold simpLabPut
  exact ite_eq_left rfl

/-!
**Lemma 72.2 · Passing an unrelated write.** Reading key i after a write at a different key k returns the old value at i.

**Proof.** The hypothesis that i differs from k is precisely the negative test of the conditional. Select the second branch with that hypothesis. The order of i and k in the premise is chosen to agree with the comparison that the definition performs.
-/

theorem simpLabMiss (t : Nat → A) (k i : Nat) (a : A)
    (h : i ≠ k) : simpLabPut t k a i = t i := by
  unfold simpLabPut
  exact ite_eq_right h

/-!
## The first downstream test

These lemmas remove a write from a read and never introduce a conditional. A proof of the premise of the second rule is required. We can make just these rules and an appropriate inequality available to simp only. This constrains the rules requested by the script and documents its principal dependencies. The simplifier still has mechanisms such as reduction and congruence, so the list should not be mistaken for a full record of all kernel dependencies.

**Example 72.3 · Querying a previous version.** Write a at i, then b at k. If i differs from k, reading i returns a.

**Proof.** Cross the outer write by the miss lemma and the inequality. This leaves a read at the key of the inner write, so apply the hit lemma. The proof does not unfold the table implementation and works for arbitrary value types.
-/

theorem simpLabReadBack (t : Nat → A) (i k : Nat) (a b : A)
    (h : i ≠ k) :
    simpLabPut (simpLabPut t i a) k b i = a := by
  simp only [simpLabHit, simpLabMiss _ k i b h]

/-!
**Exercise 72.4 · Facing the wrong way.** Suppose the caller supplies k different from i. Prove the same conclusion with a rewrite script that explicitly supplies the evidence for crossing the outer write. Identify where a missing premise would leave the proof.

**Solution.** Reverse the inequality by symmetry before applying the miss lemma. Rewrite once with this instantiated lemma and once with the hit lemma. Without a proof of distinctness the read at i might encounter an outer write at i itself. The two possible results are then a and b, so merely adding more unconditional rules that discard the outer write would be unsound.
-/

theorem simpLabReadRev (t : Nat → A) (i k : Nat) (a b : A)
    (h : k ≠ i) :
    simpLabPut (simpLabPut t i a) k b i = a := by
  rw [simpLabMiss _ k i b (Ne.symm h), simpLabHit]

/-!
**Counterexample 72.5 · A necessary premise.** Give a total table and two writes at possibly coincident keys for which the answer of the first write is lost.

**Proof.** Start with the constant zero table and use key three twice. Write one and then two. The last write supplies two, a natural number distinct from one. This single computation rules out an unconditional version of Example 72.3.
-/

theorem simpLabClash :
    simpLabPut (simpLabPut (fun _ => 0) 3 1) 3 2 3 ≠ 1 := by
  rw [simpLabHit]
  decide

/-!
When documenting a conditional rule, write down a small pair of tests. In the positive test the proof of the premise is already a local variable. In the second test leave out that premise. For the miss rule the second test should force a decision about what to do with an unknown comparison. The two-key counterexample tells us why this test is mathematically meaningful, even though the automation itself is only a convenience.

A practical review begins by comparing the left sides of proposed rules with the expressions that appear in client goals. Here the decisive distinction is the final argument. A write being passed as a table to another operation has no query key yet. Neither lookup rule should fire at that point. The next chapter prepares a separate set of laws for expressions whose result is itself a table.
-/

/-!
# 73. Choosing a direction for table laws

A team has found hundreds of occurrences of two consecutive writes at the same key. Another team wants to permute writes so that edits to nearby keys will be easier to review. Both requests motivate true equations of tables. Their suitability as simplification rules requires a separate judgment.

Tables are functions. To prove two tables equal, fix an arbitrary query i and show that the answers agree. This step uses function extensionality. Then split on precisely the comparisons that govern the reads. Keeping this proof pattern inside the library means each application can use the resulting table equality without opening a fresh case analysis.

**Theorem 73.1 · The outer write wins.** Writing a then b at the same key k gives the same table as writing b alone at k.

**Proof.** At a query i equal to k, both sides return b by the hit lemma. If i differs from k, every write is missed. Both tables then answer with the original t i. Equality at every query proves the result.
-/

theorem simpLabShadow (t : Nat → A) (k : Nat) (a b : A) :
    simpLabPut (simpLabPut t k a) k b = simpLabPut t k b := by
  funext i
  by_cases h : i = k
  · subst i
    simp only [simpLabHit]
  · rw [simpLabMiss _ k i b h, simpLabMiss _ k i a h,
      simpLabMiss _ k i b h]

/-!
**Proposition 73.2 · Writing the existing value.** Storing the current answer at its own key leaves the whole table unchanged.

**Proof.** At the chosen key the new value is the old answer by construction. Every other query misses the write. Use extensionality to assemble these two cases into equality of tables.
-/

theorem simpLabSelf (t : Nat → A) (k : Nat) :
    simpLabPut t k (t k) = t := by
  funext i
  by_cases h : i = k
  · subst i
    exact simpLabHit t k _
  · exact simpLabMiss t k i _ h

/-!
Both equations remove a write in the displayed direction. This is an attractive local criterion when the desired output is a short series of edits. Reversing the second equation would introduce a fresh choice of key that the right side does not even mention. A manual proof can supply this choice explicitly. A general-purpose simplifier has no reason to choose one arbitrary key over another.

**Theorem 73.3 · Independent writes commute.** Two writes at distinct keys i and j may be performed in either order without affecting the final table.

**Proof.** Compare the tables at an arbitrary query k. If k equals i, the write at j is missed wherever it occurs and the answer is a. If k equals j, the symmetric argument gives b. If k equals neither, both writes are missed on both sides. The final branch uses two separate inequalities for the same query.
-/

theorem simpLabSwap (t : Nat → A) (i j : Nat) (a b : A)
    (d : i ≠ j) :
    simpLabPut (simpLabPut t i a) j b =
      simpLabPut (simpLabPut t j b) i a := by
  funext k
  by_cases x : k = i
  · subst k
    rw [simpLabMiss _ j i b d, simpLabHit, simpLabHit]
  by_cases y : k = j
  · subst k
    rw [simpLabMiss _ i j a (Ne.symm d), simpLabHit, simpLabHit]
  rw [simpLabMiss _ j k b y, simpLabMiss _ i k a x,
    simpLabMiss _ i k a x, simpLabMiss _ j k b y]

/-!
## A local experiment

Swapping two writes preserves their number. Another swap can undo the first, and a uniform order on keys may have no connection with the order in which a particular client needs to expose its edits. Keep the swap available for explicit use. For a local experiment add the two shrinking laws and the two read laws to the current simp set. The anonymous section confines this choice to the example that follows.
-/

section

attribute [local simp] simpLabHit simpLabMiss
attribute [local simp] simpLabShadow simpLabSelf

/-!
**Example 73.4 · A scoped policy.** Store the old answer at i. Then write a and b successively at j. The resulting table equals the original table updated only at j with b, even when i and j coincide.

**Proof.** Remove the redundant initial write by Proposition 73.2. The two consecutive writes at j collapse by the outer-write theorem. The local attributes make both rules available to an unqualified invocation of simp. No relation between the keys was used.
-/

theorem simpLabScoped (t : Nat → A) (i j : Nat) (a b : A) :
    simpLabPut (simpLabPut (simpLabPut t i (t i)) j a) j b =
      simpLabPut t j b := by
  simp

end

/-!
**Exercise 73.5 · Exposing a buried write.** Write a at i, b at j and c at i, with i and j distinct. Remove the first write while leaving the last two in their original order. Use just one swap.

**Solution.** Swap the first two writes using the given inequality. The two writes at i are now adjacent, and the outer one wins. The remaining writes are b at j followed by c at i. This proof records the purpose of the permutation. No automatic sorting of keys is needed.
-/

theorem simpLabBuried (t : Nat → A) (i j : Nat) (a b c : A)
    (d : i ≠ j) :
    simpLabPut (simpLabPut (simpLabPut t i a) j b) i c =
      simpLabPut (simpLabPut t j b) i c := by
  rw [simpLabSwap t i j a b d, simpLabShadow]

/-!
To reproduce the local experiment, compare the last two examples in this chapter. One uses the collection assembled within the inner section. The other names the permutation explicitly and then eliminates the newly exposed overlap. If the first proof stops working after editing the attributes, substitute the two named shrinking laws in a simp only call. If this repair succeeds, inspect why the automatic rules changed before committing the repair. The local experiment may be the only test that exercises registration of those laws.

A library can document which lemmas it expects clients to invoke explicitly and which it registers for automation. This matters in a migration. A theorem can retain its name and type while the removal of its simp attribute silently changes how downstream proofs proceed.
-/

/-!
# 74. Do overlapping rewrites agree?

A proof engineer submits a rule deleting a superseded write. Three consecutive writes at the same key expose two possible first rewrites. Removing the oldest write yields a different edit history from removing the middle one. The two histories agree as functions by Chapter 73. Will further rewrites bring them to the very same syntax?

**Figure 74 · Overlapping deletions.** At a single key the newest element is on the left. Removing either superseded value first still permits a common result.

This distinction matters whenever a later proof matches a pattern in the simplified output. To study it, isolate a small rewriting problem from the surrounding Lean language. A history is a list of values for a single fixed key, newest first. The elementary edit replaces two adjacent values by the newer one. A reduction may perform no edit, delete the second entry, act below an unchanged first entry, or chain reductions. The term confluence means that whenever one history reduces to two histories, those two can in turn reduce to a common history.
-/

inductive SimpLabRed : List A → List A → Prop where
  | stay (u) : SimpLabRed u u
  | erase (a b : A) (u) : SimpLabRed (a :: b :: u) (a :: u)
  | deeper (a : A) {u v} : SimpLabRed u v →
      SimpLabRed (a :: u) (a :: v)
  | thenDo {u v w} : SimpLabRed u v → SimpLabRed v w →
      SimpLabRed u w

def simpLabCanon : List A → List A
  | [] => []
  | a :: _ => [a]

/-!
**Example 74.1 · The first overlap.** From the history c, b, a, one path deletes b and then a. Another deletes a and then b. Give reductions for both paths, exhibiting their intervening lists and their common target.

**Proof.** At the root, erasing the second element of c, b, a produces c, a. The next root erasure leaves c. Acting first below c erases a from the tail and leaves c, b. Again one root erasure leaves c.
-/

theorem simpLabPeak (a b c : A) :
    (SimpLabRed [c, b, a] [c, a] ∧ SimpLabRed [c, a] [c]) ∧
    (SimpLabRed [c, b, a] [c, b] ∧ SimpLabRed [c, b] [c]) := by
  exact ⟨⟨.erase c b [a], .erase c a []⟩,
    ⟨.deeper c (.erase b a []), .erase c b []⟩⟩

/-!
## A common target for every fork

Checking this overlap by hand suggests an invariant. The first element survives every erasure. Distinguish empty and nonempty histories, keeping just the leading value of the latter. We will show both that this choice is invariant under arbitrary reduction and that it can actually be reached. Either property by itself would be insufficient to prove confluence by this argument.

**Lemma 74.2 · Invariance.** If u reduces to v then their canonical histories are literally equal.

**Proof.** Induct on the reduction. Doing nothing gives reflexivity. A root erasure and a reduction below a fixed head both preserve the first element by construction, so both canonical lists are the same singleton. For a chain compose the two induction equalities through the canonical form of the middle list.
-/

theorem simpLabInvariant {u v : List A} (h : SimpLabRed u v) :
    simpLabCanon u = simpLabCanon v := by
  induction h with
  | stay u => rfl
  | erase a b u => rfl
  | deeper a _ _ => rfl
  | thenDo _ _ left right => exact left.trans right

/-!
**Lemma 74.3 · Reachability.** Every history reduces to its canonical history.

**Proof.** An empty list stays fixed. For a nonempty list hold the leading value a fixed and induct on the remaining tail. If that tail is empty, staying put suffices. If the tail begins with b, erase b at the root and continue by the induction reduction for the shorter tail. The leading a never changes.
-/

theorem simpLabReach (u : List A) :
    SimpLabRed u (simpLabCanon u) := by
  cases u with
  | nil => exact .stay []
  | cons a t =>
    change SimpLabRed (a :: t) [a]
    induction t with
    | nil => exact .stay _
    | cons b t ih => exact .thenDo (.erase a b t) ih

/-!
**Theorem 74.4 · Confluence for one key.** If u reduces to v and to w, some list z can be reached by reduction from both v and w.

**Proof.** Choose the canonical history of u as z. The two invariance equalities identify this list with the canonical histories of v and w respectively. Apply reachability to v and to w. No information about which edits were tried first is needed.
-/

theorem simpLabConfluent {u v w : List A}
    (p : SimpLabRed u v) (q : SimpLabRed u w) :
    ∃ z, SimpLabRed v z ∧ SimpLabRed w z := by
  refine ⟨simpLabCanon u, ?_, ?_⟩
  · rw [simpLabInvariant p]
    exact simpLabReach _
  · rw [simpLabInvariant q]
    exact simpLabReach _

/-!
**Exercise 74.5 · Auditing an extra rule.** A proposed rule removes the newest of two adjacent writes. Show that it cannot in general be expressed by our existing reductions.

**Solution.** Take two natural values zero and one in that order. The proposed result is the singleton one. Invariance would identify the singleton zero with the singleton one, an impossibility. The proposal would change the value visible at the key.
-/

theorem simpLabWrongWay : ¬ SimpLabRed [0, 1] [1] := by
  intro h
  exact (by decide : [0] ≠ [1]) (simpLabInvariant h)

/-!
There is a subtlety in asking whether reduction terminates. Our relation includes staying put. A sequence of reductions can therefore be written down forever by repeating a single list. A termination question for an implementation should count only proper erasures, each of which removes one entry. The confluence proof above avoids relying on any claim of termination for the reflexive relation.

The theorem concerns a small relation that we specified. It makes no confluence assertion about all the rules installed in Lean. Even adding several keys would require deciding whether orders of independent writes should be identified, and what a canonical output should look like in that larger problem.
-/

/-!
# 75. Repairing a failing simp proof

A maintenance ticket contains only the declaration name and the message that simp made no progress. The declaration reads a past value from a table. Before changing the simplifier set, ask which inference is missing. Matching the head of a read, proving that two keys differ and transporting an equality through a client operation are three different tasks. One can isolate them with very small terms.

Here is a failure that can be reproduced while working through this laboratory in its pinned Lean environment. In the proof of Example 72.3, listing just the two generic lookup rules and the inequality h in simp only left the original goal unchanged in our test. Giving the miss rule the relevant keys and the proof h made the rewrite succeed. A diagnosis need not speculate about the internal search order of the simplifier. The operational question is whether a particular instantiated equality can solve a particular part of the goal.

## Inspect the goal after one rewrite

**Example 75.1 · Naming a troublesome step.** After writing a at i and b at a different key j, an arbitrary observation f of the answer at i is f a. Isolate the fact that removes only the outer write.

**Proof.** First form the equality called cross below. Its left side is the exact query underneath f and its right side still contains the inner write. It needs the proof that i differs from j. Rewriting with cross inside the observation produces a direct hit, and rewriting the hit finishes. Nothing about f, even injectivity, has been used.
-/

theorem simpLabObserve {B : Type} (f : A → B) (t : Nat → A)
    (i j : Nat) (a b : A) (d : i ≠ j) :
    f (simpLabPut (simpLabPut t i a) j b i) = f a := by
  have cross : simpLabPut (simpLabPut t i a) j b i =
      simpLabPut t i a i :=
    simpLabMiss _ j i b d
  rw [cross, simpLabHit]

/-!
A useful intermediate checkpoint has a complete type, so it can fail locally if a refactor changes the order of arguments. To test whether the surrounding function is responsible, replace the rewrites by congruence with f applied to Example 72.3. This uses exactly the same mathematical evidence in a different proof structure.

**Proposition 75.2 · Repair at the hypothesis.** Suppose a client already knows that every query to a table after two writes at k satisfies a predicate P. Derive that P holds on the latest value.

**Proof.** Specialize the client hypothesis at k. The resulting fact contains a read at the outer written key. Rewrite only in that fact with the hit lemma. It is now a proof of P applied to the latest value. The target never contained the redex, so simplifying the target alone could not perform this step.
-/

theorem simpLabAt (t : Nat → A) (k : Nat) (a b : A)
    (P : A → Prop)
    (h : ∀ i, P (simpLabPut (simpLabPut t k a) k b i)) :
    P b := by
  have hk := h k
  simp only [simpLabHit] at hk
  exact hk

/-!
## When the goal has changed its form

A caller supplies a proof about a short table expression. The goal uses the longer expression produced by an earlier version of the library. The command simpa using can simplify the supplied fact and the goal to matching forms. Supplying the relevant equality explicitly also documents the expected interface.

**Example 75.3 · Adapting an existing result.** Let P be any predicate on tables. If P holds after a single write of b at k, it also holds after writing a at k immediately before that write of b.

**Proof.** The outer-write law identifies the two table expressions. Substitute this equality under P. The result is the given fact. No extensionality property of P has to be proved separately because the table law gives equality of its arguments.
-/

theorem simpLabAdapt (t : Nat → A) (k : Nat) (a b : A)
    (P : (Nat → A) → Prop) (h : P (simpLabPut t k b)) :
    P (simpLabPut (simpLabPut t k a) k b) := by
  simpa only [simpLabShadow] using h

/-!
**Exercise 75.4 · When the correct answer is conditional.** A caller asks for the result of reading key i after writing at keys j and k, with no facts about those keys. Give a formula that covers all cases. Explain why it might be wiser to keep this formula for explicit use.

**Solution.** First ask if i equals k. If so, return the second value. Otherwise ask if i equals j. Return the first value in that case and the old table answer otherwise. Both comparisons follow from unfolding the two writes. If applied automatically at every read, this formula could expose many nested conditionals before a caller supplies enough information to choose branches.
-/

theorem simpLabBranches (t : Nat → A) (i j k : Nat) (a b : A) :
    simpLabPut (simpLabPut t j a) k b i =
      if i = k then b else if i = j then a else t i := by
  rfl

/-!
**Exercise 75.5 · Returning to the narrow interface.** Prove the answer is the original t i when neither key matches. Avoid unfolding the table and avoid case splits.

**Solution.** Apply the miss lemma to the outer write with the inequality involving k. Its right side is a read of the inner write. Apply the miss lemma again using the inequality involving j. Transitivity gives the desired equality. The order of these proofs follows the actual expression tree.
-/

theorem simpLabPass (t : Nat → A) (i j k : Nat) (a b : A)
    (ij : i ≠ j) (ik : i ≠ k) :
    simpLabPut (simpLabPut t j a) k b i = t i := by
  exact (simpLabMiss _ k i b ik).trans (simpLabMiss t j i a ij)

/-!
For a failing proof in a large file, move the smallest relevant statement into a temporary section with its actual variables and imports. Keep the failing version only during investigation. End the repair with an example in the maintained test suite that uses the intended client interface. A test that unfolds the entire implementation can pass while the public rewrite rules are missing.
-/

/-!
# 76. Refactoring behind the lookup laws

An application must record which edits were made, in addition to answering queries. Replace a function table by an initial function and a list of edits. Each edit stores a key and a value. The head of the list is the newest edit. A lookup traverses the list until it finds its key and falls back to the initial function if the key is absent. The history itself is now observable.

There are two ways to interpret the list. We can search it on demand. Alternatively we can reconstruct an old-style table by applying all edits from the oldest to the newest. The agreement theorem between these two interpretations will let us reuse the existing lookup laws and will pinpoint a law about tables that fails for full histories.
-/

abbrev SimpLabLog (V : Type) := List (Nat × V)

def simpLabFind (base : Nat → A) : SimpLabLog A → Nat → A
  | [], i => base i
  | (k, a) :: xs, i =>
    if i = k then a else simpLabFind base xs i

def simpLabBuild (base : Nat → A) : SimpLabLog A → Nat → A
  | [] => base
  | (k, a) :: xs => simpLabPut (simpLabBuild base xs) k a

/-!
**Theorem 76.1 · A bridge for all histories.** The lookup function of any edit history is equal to the table reconstructed from that history and the same base.

**Proof.** Induct on the list. Both operations on an empty list give the base at every query. For a nonempty list expose the key and value of the newest edit. By extensionality, fix any query i. Search either returns the new value or searches the tail. Replace this latter lookup by reconstruction of the tail using the induction equality. The resulting conditional is exactly the definition of an old-style write at the query i.
-/

theorem simpLabBridge (base : Nat → A) (xs : SimpLabLog A) :
    simpLabFind base xs = simpLabBuild base xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k, a⟩ := p
    funext i
    rw [simpLabFind, ih]
    rfl

/-!
**Corollary 76.2 · The migrated hit.** Looking up k in a history with newest edit at k returns the newest value.

**Proof.** Transfer the query to the reconstructed table. The outer operation is a write at k, where the old hit theorem applies. This is also a small regression test for the interoperability of both representations.
-/

theorem simpLabLogHit (base : Nat → A) (xs : SimpLabLog A)
    (k : Nat) (a : A) :
    simpLabFind base ((k, a) :: xs) k = a := by
  rw [simpLabBridge, simpLabBuild, simpLabHit]

/-!
**Corollary 76.3 · The migrated miss.** For i different from k, looking up i after adjoining a new edit at k gives the result of looking up i in the previous history.

**Proof.** Transfer both queries to reconstructed tables. The longer history reconstructs as one extra write to the table for the shorter history. Apply the old miss theorem using the given inequality.
-/

theorem simpLabLogMiss (base : Nat → A) (xs : SimpLabLog A)
    (k i : Nat) (a : A) (h : i ≠ k) :
    simpLabFind base ((k, a) :: xs) i = simpLabFind base xs i := by
  rw [simpLabBridge, simpLabBridge, simpLabBuild]
  exact simpLabMiss _ k i a h

/-!
## Deciding which equalities survive

**Proposition 76.4 · Observational shadowing.** When the two newest writes have the same key, removing the older of these two gives precisely the same lookup function.

**Proof.** Express both functions as reconstructed tables by the bridge. Unfold the reconstruction of the two edits. The resulting equality is the outer-write theorem from Chapter 73 applied to the reconstruction of the common tail.
-/

theorem simpLabLogShadow (base : Nat → A) (xs : SimpLabLog A)
    (k : Nat) (a b : A) :
    simpLabFind base ((k, b) :: (k, a) :: xs) =
      simpLabFind base ((k, b) :: xs) := by
  rw [simpLabBridge, simpLabBridge]
  exact simpLabShadow (simpLabBuild base xs) k a b

/-!
**Counterexample 76.5 · The audit observer.** The histories compared in the preceding proposition are unequal as lists, even if the two recorded values are equal.

**Proof.** Equal lists have equal lengths. The two lists have respectively two and one entries in addition to the shared tail. These lengths differ for every finite tail. Thus a client reporting the number of edits can distinguish histories that answer every query identically.
-/

theorem simpLabLogDifferent (xs : SimpLabLog A)
    (k : Nat) (a b : A) :
    (k, b) :: (k, a) :: xs ≠ (k, b) :: xs := by
  intro h
  have e := congrArg List.length h
  simp only [List.length_cons] at e
  omega

/-!
**Exercise 76.6 · A downstream migration test.** Recreate Example 72.3 for a client holding a base and a history. Give a short simplification proof referencing only the new lookup interface. Keep the old representation out of the statement and the proof script.

**Solution.** Place the two new edits at the front with the last write first. Instantiate the miss theorem on the outer edit with evidence that the query is different. Apply the new hit theorem to the remaining query. A later migration can preserve this script by preserving the two lookup statements, even if its bridge theorem changes completely.
-/

theorem simpLabMigrated (base : Nat → A) (xs : SimpLabLog A)
    (i j : Nat) (a b : A) (d : i ≠ j) :
    simpLabFind base ((j, b) :: (i, a) :: xs) i = a := by
  simp only [simpLabLogMiss _ _ j i b d, simpLabLogHit]

/-!
For code review, classify an old theorem by which observations its conclusion permits. A theorem about query answers migrates through the bridge. A theorem about equality of old tables can give equality of lookup functions. If the new application demands literal equality of histories, a fresh proof obligation has appeared. The length observer above shows that such an obligation can be false for a perfectly good migration of the lookup service.
-/

end

/-!
# 77. A composition convention changes

A library for iterating transformations has grown up around the phrase first f, then g. Its authors wrote the product of f and g in this order, so the value at x was g applied to f applied to x. They now want to share lemmas with a group using ordinary function composition. In that convention the product of f and g applies g first. The proposed change preserves the types of the two arguments. A careless search and replace can turn well-typed programs into well-typed programs with different meanings.

This lab will move the library in stages. We first freeze the old behavior and choose tests that can detect a reversal. Then we install a translation, port a client processing lists, examine a misleading test suite and finally remove the old operation from an evaluator. At each stage the quantity we promise to preserve is the output at every input.

## Separate types during the transition

An endomorphism of X here means any function from X to itself. We wrap one such function in a record for the old interface and one in a different record for the new interface. Keep the projection explicit. A library using the same underlying type for both versions could silently feed a value from one convention into a function expecting the other.
-/

section

variable {X : Type}

structure PortOld (X : Type) where
  run : X → X

structure PortNew (X : Type) where
  run : X → X

def portThen (f g : PortOld X) : PortOld X :=
  ⟨fun x => g.run (f.run x)⟩

def portComp (f g : PortNew X) : PortNew X :=
  ⟨fun x => f.run (g.run x)⟩

/-!
**Lemma 77.1 · Equality through the interface.** Two new records are equal when their outputs agree at every input.

**Proof.** Expose the single field of each record. The hypothesis now states pointwise equality of the two stored functions. Apply function extensionality and then apply the record constructor to this equality. The absence of other fields matters. A cache of evaluation costs, for example, would introduce another comparison.
-/

theorem portExt {f g : PortNew X} (h : ∀ x, f.run x = g.run x) :
    f = g := by
  cases f with
  | mk u =>
    cases g with
    | mk v =>
      exact congrArg PortNew.mk (funext h)

/-!
**Proposition 77.2 · Associativity survives.** Each of the two products is associative on its own record type.

**Proof.** In the old convention either parenthesization of f, g, h evaluates by applying f, then g, then h. In the new convention either parenthesization of a, b, c evaluates by applying c, then b, then a. In both cases unfolding the definitions reduces the pair of records to the same term. Thus a passing associativity test alone gives no evidence about which convention is in use.
-/

theorem portAssoc (f g h : PortOld X) (a b c : PortNew X) :
    portThen (portThen f g) h = portThen f (portThen g h) ∧
    portComp (portComp a b) c = portComp a (portComp b c) := by
  exact ⟨rfl, rfl⟩

/-!
## A fixture that separates the products

Use natural numbers as states. One operation advances the state by one. The other doubles it. In a library for manipulating positions in an array, these can represent moving to the next position and rescaling an index after inserting a new item between every pair of consecutive positions.
-/

def portAdvance : PortOld Nat := ⟨fun n => n + 1⟩
def portDouble : PortOld Nat := ⟨fun n => n + n⟩

/-!
**Example 77.3 · Pinning the order.** On input three the old product of advance and double yields eight. Their new product, formed by putting the same functions in the same argument slots, yields seven.

**Proof.** Advancing three gives four and doubling four gives eight. Doubling three gives six and advancing six gives seven. Evaluation of the projections follows exactly these two calculations. Retain both expected results in a test, since swapping the names of the fixtures would also produce a discrepancy without preserving the intended convention.
-/

theorem portFixture :
    (portThen portAdvance portDouble).run 3 = 8 ∧
    (portComp ⟨portAdvance.run⟩ ⟨portDouble.run⟩).run 3 = 7 := by
  exact ⟨rfl, rfl⟩

/-!
**Exercise 77.4 · How lucky was the test?** Prove that the same pair separates the two conventions at every natural input. Determine the exact gap between the two answers.

**Solution.** At n the old output is the sum of two copies of n plus two. The new output is the sum of two copies of n plus one. The old output is therefore the successor of the new output. In Lean expose the operations at the point of comparison, leaving only an equality about addition. A proof at arbitrary n rules out accidental agreement at a different test input.
-/

theorem portGap (n : Nat) :
    (portThen portAdvance portDouble).run n =
      (portComp ⟨portAdvance.run⟩ ⟨portDouble.run⟩).run n + 1 := by
  change n + 1 + (n + 1) = n + n + 1 + 1
  omega

/-!
The two records have intentionally different types even though they carry the same data. This makes every crossing of the interface a possible site for an explicit check. Once the port is complete only the new record should occur in the implementation delivered to new clients.
-/

/-!
# 78. An adapter for old clients

A client importing the old library expects both an operation and a statement about how it acts. Retaining an old spelling for a new operation with different semantics would mislead that client. Instead give the client a compatibility function that implements the old operation in terms of the new one, with the old evaluation law as a theorem.

**Figure 78 · Translation of a product.** The lower product takes the upgraded arguments in reverse order. Dropping this reversal changes the action on a client.

Define an upgrade by copying the stored function into a new record. Define a downgrade by copying in the reverse direction. These conversions change the interface available to the caller. Neither conversion touches the input or output of the represented endomorphism.

## Crossing in both directions
-/

def portUp (f : PortOld X) : PortNew X := ⟨f.run⟩

def portDown (f : PortNew X) : PortOld X := ⟨f.run⟩

/-!
**Lemma 78.1 · Round trips.** Downgrading an upgraded old record returns it, and upgrading a downgraded new record returns it.

**Proof.** In each direction both conversions unwrap and rewrap the same field. A record with its original field is equal to the original record by the record equality rule built into this representation. The proof needs no hypothesis about the stored function and makes no claim that it has a functional inverse.
-/

theorem portRound (f : PortOld X) (a : PortNew X) :
    portDown (portUp f) = f ∧ portUp (portDown a) = a := by
  exact ⟨rfl, rfl⟩

/-!
**Theorem 78.2 · Reversal law.** Upgrading the old product of f and g gives the new product of upgraded g and upgraded f in that order.

**Proof.** Test the proposed equality at x. The upgraded old product first applies the stored function of f and then that of g. The outer function on the new side is g and its inner argument is the output of f. These expressions coincide. Apply the interface equality lemma. The mathematical name for a map reversing the order of multiplication in this way is an antihomomorphism.
-/

theorem portReverse (f g : PortOld X) :
    portUp (portThen f g) = portComp (portUp g) (portUp f) := by
  apply portExt
  intro x
  rfl

/-!
## Keeping the old signature

The adapter accepts old records and returns an old record. Inside its body it upgrades both inputs and reverses their order at the call to the new operation. Downgrading the result completes the implementation. This retains old code at the boundary and lets a project migrate consumers one by one.
-/

def portCompat (f g : PortOld X) : PortOld X :=
  portDown (portComp (portUp g) (portUp f))

/-!
**Proposition 78.3 · Replacing a call site.** For any old records f and g the adapter returns exactly the original product. Consequently any client taking that record as its argument gives the same output.

**Proof.** Rewrite the new product in the adapter backward by the reversal law. The remaining expression is the downgrade of an upgrade, so the round trip lemma applies. To obtain the client statement apply the client function to both sides of this equality. The output type is arbitrary, allowing a client to return a further function or a mathematical proposition.
-/

theorem portSubstitute {Y : Type} (client : PortOld X → Y)
    (f g : PortOld X) :
    portCompat f g = portThen f g ∧
      client (portCompat f g) = client (portThen f g) := by
  have eq : portCompat f g = portThen f g := by
    unfold portCompat
    rw [← portReverse]
    exact (portRound _ (portUp f)).1
  exact ⟨eq, congrArg client eq⟩

/-!
## Is there another translation?

Someone suggests preserving the argument order by choosing a more ingenious upgrade. Perhaps the implementation could encode some hidden information in its representation of the function. The promised agreement at every input makes this proposal very restrictive.

**Exercise 78.4 · An impossible pair of promises.** On the natural numbers rule out any translation from old to new records which both preserves all outputs and takes every old product to the new product in the same argument order.

**Solution.** Suppose a proposed translation preserves outputs. By extensionality its value at each f is equal to the ordinary upgrade. Apply the proposed product law to advance and double. Substitute the ordinary upgrades on both sides and evaluate at three. The fixture from Chapter 77 would identify eight and seven. This contradiction depends only on the observable behavior promised by the translator.
-/

theorem portImpossible :
    ¬ ∃ u : PortOld Nat → PortNew Nat,
      (∀ f x, (u f).run x = f.run x) ∧
      ∀ f g, u (portThen f g) = portComp (u f) (u g) := by
  rintro ⟨u, same, law⟩
  have fixed : ∀ f, u f = portUp f := fun f => portExt (same f)
  have eq := law portAdvance portDouble
  rw [fixed, fixed, fixed] at eq
  have bad : (8 : Nat) = 7 :=
    congrArg (fun p : PortNew Nat => p.run 3) eq
  contradiction

/-!
A theorem about the adapter can now serve as a temporary dependency for old clients. The next stage replaces an entire recursive client at once. Its public contract mentions a sequence of actions, so a single local replacement at the product operation may be hard to see in the source.
-/

/-!
# 79. Porting a client that stores lists

The first client stores a pipeline as a list of actions in execution order. Users can save the list and load it in a later version of the library. Changing the meaning of a saved list would be an especially costly regression. We will keep that meaning fixed and change the representation used during evaluation.

Write oldFold for a recursive product under the old convention. Its first item executes first. The new product evaluator reads a list as a mathematical expression whose outermost function is written first. Define both empty products to be the identity transformation. The old fold has a direct port that keeps the input list unchanged and reverses the arguments at each multiplication. A second solution changes the list at the input boundary.

## Two evaluators and a direct port
-/

def portOldFold : List (PortOld X) → PortOld X
  | [] => ⟨id⟩
  | f :: fs => portThen f (portOldFold fs)

def portProduct : List (PortNew X) → PortNew X
  | [] => ⟨id⟩
  | a :: as => portComp a (portProduct as)

def portDirect : List (PortOld X) → PortNew X
  | [] => ⟨id⟩
  | f :: fs => portComp (portDirect fs) (portUp f)

/-!
**Theorem 79.1 · The direct port.** On every old list the direct port returns the upgrade of the original fold.

**Proof.** Induct on the list. At the empty list both functions return the identity in a new record. In the step replace the recursively ported tail by the upgrade of the old tail product. Now the new product has the upgraded tail on the left and the upgraded head on the right. This is the reversal law for the old product of the head and the tail, read backward.
-/

theorem portDirectLaw (fs : List (PortOld X)) :
    portDirect fs = portUp (portOldFold fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [portDirect, ih, portOldFold, portReverse]

/-!
## Converting the saved data

Suppose the new library already has an optimized evaluator satisfying the product specification. We would like to give it one new list. Upgrade each entry and reverse the list so that the first action in the saved file becomes the innermost function in the expression. To verify this conversion we need to understand concatenation on the evaluator side.

**Lemma 79.2 · Cutting a product.** The product of a concatenation of two new lists is the new composition of the two individual products, in list order.

**Proof.** Induct on the first list. In the empty case the left operand of composition is the identity, so both sides are the second product. At a head a, expand the product and use the induction hypothesis on the tail. The resulting expression composes a with the composition of two tail products. Reassociate to obtain the product of the first list composed with the second product.
-/

theorem portProductAppend (as bs : List (PortNew X)) :
    portProduct (as ++ bs) =
      portComp (portProduct as) (portProduct bs) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, portProduct, ih, portProduct]
    rfl

/-!
**Proposition 79.3 · Reversing at the boundary.** Upgrading every entry, reversing the resulting list and using the new evaluator gives exactly the direct port.

**Proof.** For an empty list the two evaluators agree by definition. For a head f, reversal of the mapped list puts the upgraded head into a singleton at the very end. Split the new product at that singleton. By induction the first factor equals the direct port of the tail. The second is just the upgraded head composed with identity. This reduces to the recursive equation of the direct port.
-/

theorem portConvert (fs : List (PortOld X)) :
    portProduct (fs.map portUp).reverse = portDirect fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, List.reverse_cons, portProductAppend, ih]
    rfl

/-!
**Corollary 79.4 · A promise to the file owner.** Evaluating the converted list at any x returns the value of the old fold at x.

**Proof.** First replace the converted evaluation by the direct port, then replace that by the upgraded old product. The upgrade leaves its function untouched. This proof is independent of any later optimization whose specification still gives the same new product.
-/

theorem portSaved (fs : List (PortOld X)) (x : X) :
    (portProduct (fs.map portUp).reverse).run x =
      (portOldFold fs).run x := by
  rw [portConvert, portDirectLaw]
  rfl

/-!
## A failure to include in the tests

**Exercise 79.5 · A redundant repair.** An importer reverses the old list before passing it to the direct port. Use the two operations from Chapter 77 to find a saved list and an input where this returns a wrong answer. Identify which reasoning step would have justified the reversal for the other evaluator.

**Solution.** Save advance followed by double and take input three. The original answer is eight. Reversal followed by the direct port gives seven because the direct port already preserves the order of execution of the list it receives. The singleton in the proof of Proposition 79.3 belonged at the end only when using the new product evaluator. Reusing the same reversal with the direct port changes the intended function.
-/

theorem portTwice :
    let fs := [portAdvance, portDouble]
    (portOldFold fs).run 3 = 8 ∧
      (portDirect fs.reverse).run 3 = 7 := by
  exact ⟨rfl, rfl⟩

/-!
The proof concerns lists that have already been decoded into the indicated old values. If the saved representation has a parser, equality of decoded actions across parser versions is an additional obligation. It should be tested at the boundary where bytes become actions.
-/

/-!
# 80. When every regression test passes

Another client uses a single transition f. Its tests compare the effect of taking m steps and then n steps with the effect of taking a total of m plus n steps. The test suite contains thousands of different counts and starting states. A version with the argument order accidentally reversed passes every one. Is the implementation safe to adopt?

First isolate the exact condition for omitting the change of order. At a given pair of old actions we want the upgraded old product to equal the new product of the upgrades in the original order. Since upgrading exposes the same functions, the obstruction can be expressed entirely in terms of function values.

## The blind spot

**Theorem 80.1 · Criterion for an unchanged call.** The new product in the original argument slots agrees with the upgraded old product if and only if the two underlying functions commute at every input.

**Proof.** From equality of records obtain equality after evaluation at an arbitrary x. Unfold the two products. The resulting equation says precisely that applying g and then f gives the same result as applying f and then g. Conversely a proof of this equation at every x supplies the hypothesis of the interface equality lemma.
-/

theorem portCommute (f g : PortOld X) :
    portComp (portUp f) (portUp g) = portUp (portThen f g) ↔
      ∀ x, f.run (g.run x) = g.run (f.run x) := by
  constructor
  · intro h x
    exact congrArg (fun a : PortNew X => a.run x) h
  · intro h
    exact portExt h

/-!
Consider powers of the transition. Define the zeroth iterate as identity. The successor performs one step first and then the preceding iterate. A law about addition will identify a large family of commuting pairs without any particular knowledge of f.
-/

def portIter (f : PortOld X) : Nat → PortOld X
  | 0 => ⟨id⟩
  | n + 1 => portThen f (portIter f n)

/-!
**Lemma 80.2 · Splitting an iterate.** Applying m steps of f followed by n steps has the same effect as applying the iterate indexed by m plus n.

**Proof.** Induct on m, allowing the initial state to change. With zero steps in the first block only the second block remains. In the successor case peel off the first step, leaving m steps and then n steps at the new state. Induction combines these into m plus n steps. The successor rule for addition and the definition of iteration put the peeled step back at the front.

Pay attention to which count the induction follows. The defining equation for the iterate exposes an initial step. It is particularly convenient to shorten the block that is about to execute first.
-/

theorem portSplit (f : PortOld X) (m n : Nat) (x : X) :
    (portIter f n).run ((portIter f m).run x) =
      (portIter f (m + n)).run x := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (f.run x)

/-!
**Proposition 80.3 · An entire family of insensitive tests.** At every pair of powers of one transition, the migration with unchanged argument slots agrees with the correct upgrade.

**Proof.** Apply the commutation criterion. The two orders of application reduce by the splitting lemma to the iterates indexed by the two orders of addition. Commutativity of addition identifies these counts. This uses no algebraic law on X and applies to irreversible transitions as well as permutations.
-/

theorem portPowers (f : PortOld X) (m n : Nat) :
    portComp (portUp (portIter f m)) (portUp (portIter f n)) =
      portUp (portThen (portIter f m) (portIter f n)) := by
  apply (portCommute _ _).mpr
  intro x
  rw [portSplit, portSplit, Nat.add_comm n m]

/-!
## Designing a more informative sample

How many distinct inputs should be tested? For this particular fault, increasing the number of inputs without changing the operations is futile on commuting pairs. Even a test using different operations can be unlucky at a particular input.

**Exercise 80.4 · One accidental equality.** Exhibit two transformations of the natural numbers that commute when evaluated at zero and fail to commute when evaluated at one. Show that the proposed migration with unchanged slots fails on their records.

**Solution.** Take squaring and doubling. At zero either composition gives zero. At one, squaring after doubling returns four and doubling after squaring returns two. If the product with unchanged slots were correct the criterion would imply equality at one as well. This example separates a poor choice of inputs from the stronger failure of a whole family of commuting operations.
-/

theorem portAccident :
    let f : PortOld Nat := ⟨fun x => x * x⟩
    let g := portDouble
    f.run (g.run 0) = g.run (f.run 0) ∧
      f.run (g.run 1) ≠ g.run (f.run 1) ∧
      portComp (portUp f) (portUp g) ≠ portUp (portThen f g) := by
  intro f g
  have diff : f.run (g.run 1) ≠ g.run (f.run 1) := by
    exact show (4 : Nat) ≠ 2 by decide
  exact ⟨rfl, diff, fun h => diff ((portCommute f g).mp h 1)⟩

/-!
A useful migration review therefore distinguishes two deliverables. A regression case with noncommuting actions protects the orientation of the test harness. The general correctness theorem protects all the cases that the harness does not enumerate. Each helps a later maintainer interpret a failure of the other.
-/

/-!
# 81. Removing the adapter

The team has one final client. It stores expressions assembled by two generations of producers. Some nodes represent an old sequence of operations. Other nodes represent a new composition. The data includes tags saying which operation each node denotes. The distinction must survive until the importer has used it. Erasing the tags first and deciding on a single global list reversal would discard indispensable information.

Our goal is to retire the old implementation from the runtime evaluator. The importer may still recognize old data. Its output will contain only new records, in precisely the order expected by the new product evaluator of Chapter 79. We will give two importers. One makes the ordering argument transparent. The second avoids repeated list concatenations.

## Specifying a mixed expression

Use a binary tree. The leaves are either old or new records. At a sequence node evaluate the left subtree first. At a composition node evaluate the right subtree first. Both nodes accept any mixture of old and new subtrees. This separates the origin of a leaf from the meaning of the operation that combines leaves.
-/

inductive PortTree (X : Type) where
  | old (f : PortOld X)
  | fresh (a : PortNew X)
  | seq (l r : PortTree X)
  | comp (l r : PortTree X)

def portTreeRun : PortTree X → X → X
  | .old f, x => f.run x
  | .fresh a, x => a.run x
  | .seq l r, x => portTreeRun r (portTreeRun l x)
  | .comp l r, x => portTreeRun l (portTreeRun r x)

/-!
**Example 81.1 · Reading the tags.** Start with an old advance. After it execute a new composition having double on the left and another old advance on the right. At input three the result is ten. Replacing just the inner composition by a sequence would give nine.

**Proof.** The first advance raises three to four. The composition next applies its right-hand advance to obtain five, then doubles five. In the alternative tree the sequence doubles four before performing the final advance. The leaf records and their positions are unchanged. Only the inner tag accounts for the different answer.
-/

theorem portTags :
    let a := PortTree.old portAdvance
    let d := PortTree.fresh (portUp portDouble)
    portTreeRun (.seq a (.comp d a)) 3 = 10 ∧
      portTreeRun (.seq a (.seq d a)) 3 = 9 := by
  exact ⟨rfl, rfl⟩

/-!
## A specification for the importer

Produce a list in the new mathematical product order, where the function to be executed last comes first. Each leaf contributes a singleton. At a sequence node the right side executes last, so its entire block comes first. At a composition node the left block comes first. The direction of this local comparison depends only on the tag at the node under consideration.
-/

def portFlat : PortTree X → List (PortNew X)
  | .old f => [portUp f]
  | .fresh a => [a]
  | .seq l r => portFlat r ++ portFlat l
  | .comp l r => portFlat l ++ portFlat r

/-!
**Theorem 81.2 · Correct order at every depth.** On any initial state the new product of the flattened tree gives the original mixed evaluation.

**Proof.** Induct on the tree while allowing the input to vary. A singleton product applies its sole action to the identity output, giving the required leaf behavior. At a sequence use the product lemma for concatenation to factor the new product as the product of the right list composed with the product of the left list. Replace the left evaluation by its induction result and then use the right induction result at this new state. At a composition use the same lemma in the other block order and apply the induction results in reverse order.

The statement quantifies over all inputs to each subtree. Testing the right subtree only at the original input would give no information about the state passed to it by the left subtree in a sequence.
-/

theorem portFlatLaw (t : PortTree X) (x : X) :
    (portProduct (portFlat t)).run x = portTreeRun t x := by
  induction t generalizing x with
  | old f => rfl
  | fresh a => rfl
  | seq l r il ir =>
    rw [portFlat, portProductAppend, portTreeRun]
    change (portProduct (portFlat r)).run
      ((portProduct (portFlat l)).run x) = _
    rw [il, ir]
  | comp l r il ir =>
    rw [portFlat, portProductAppend, portTreeRun]
    change (portProduct (portFlat l)).run
      ((portProduct (portFlat r)).run x) = _
    rw [ir, il]

/-!
## Replacing append by an accumulator

In the first importer an operation at a parent asks to append two lists that its children have already built. A long chain of such operations can repeatedly traverse the left operand of append. Instead accept a list representing the suffix already in place. Build the desired output directly in front of it. For a sequence, first build the left block against the given suffix. This yields the suffix against which to build the right block.

This order of constructing lists is independent of the order in which the final transformations will run. A proof of the invariant for every possible suffix keeps the two questions separate.
-/

def portInto : PortTree X → List (PortNew X) → List (PortNew X)
  | .old f, tail => portUp f :: tail
  | .fresh a, tail => a :: tail
  | .seq l r, tail => portInto r (portInto l tail)
  | .comp l r, tail => portInto l (portInto r tail)

/-!
**Lemma 81.3 · Suffix invariant.** Importing t into a list tail gives the flattened list of t followed by tail.

**Proof.** Induct on t, keeping the suffix variable. At a leaf prepending the single record gives the same list as appending the suffix to a singleton. At a sequence, expand the outer recursive call using the invariant for the right subtree at the longer suffix. Then expand the inner call for the left subtree. Associativity of append groups the two blocks as the flattened sequence. At a composition exchange the roles of the two subtrees in this calculation.
-/

theorem portSuffix (t : PortTree X) (tail : List (PortNew X)) :
    portInto t tail = portFlat t ++ tail := by
  induction t generalizing tail with
  | old f => rfl
  | fresh a => rfl
  | seq l r il ir =>
    rw [portInto, ir, il, portFlat, List.append_assoc]
  | comp l r il ir =>
    rw [portInto, il, ir, portFlat, List.append_assoc]

/-!
**Corollary 81.4 · The cutover.** The new product evaluator running the accumulator import with empty suffix agrees with the original mixed evaluator as a function.

**Proof.** Substitute the suffix invariant with the empty list and simplify the right identity for concatenation. For each initial state use correctness of flattening. Function extensionality identifies the two functions, so this result can be used inside a larger client without reopening the proof for each state.
-/

theorem portCutover (t : PortTree X) :
    (portProduct (portInto t [])).run = portTreeRun t := by
  rw [portSuffix, List.append_nil]
  exact funext (portFlatLaw t)

/-!
**Exercise 81.5 · Simulating a rolling upgrade.** An already converted block is stored as a new list bs. The scheduler wants to run that block first and then a still mixed tree t. Show that one call to the accumulator importer with bs as its suffix gives a correct new list for this task. Which block would execute first if the two lists were accidentally exchanged in the flattened output?

**Solution.** Replace the accumulator result by the flattened tree followed by bs. Factor the product at this boundary. The product of bs is the inner function, so apply correctness of the tree to the state obtained from that product. Exchanging the two blocks would put the flattened tree inside the composition and hence execute it first. The order-sensitive fixture of Chapter 77 can distinguish these arrangements by taking a singleton in each block.
-/

theorem portRolling (t : PortTree X) (bs : List (PortNew X))
    (x : X) :
    (portProduct (portInto t bs)).run x =
      portTreeRun t ((portProduct bs).run x) := by
  rw [portSuffix, portProductAppend]
  exact portFlatLaw t ((portProduct bs).run x)

end

/-!
The new evaluator now consumes only new records. The mixed tree, old wrapper and compatibility function can stay in a separate import library as long as old files must remain readable. A final dependency review should check that the evaluation library imports none of them. The equalities just proved establish the behavior of the specified conversion. Physical separation of modules and preservation of tags in an actual file format still have to be checked at their own boundaries.
-/

/-!
# 82. A contract for homology

Our last mathematical project begins with an expensive mistake. A client has used a pair of coordinates that the original authors intended to remove from a chain complex. They form a contractible summand. Removing them should preserve homology. It certainly does not preserve a function returning the first coordinate of a representative. Which clients deserve a migration theorem?

**Figure 82 · One period.** The same space occurs in all three positions. Applying both differentials in succession gives zero, which places boundaries among cycles.

We will build two implementations and an explicit comparison. Work with a differential vector space over the field with two elements. This is the one-periodic case of a chain complex. The same space and endomorphism occur in every degree. Thus we can study cycles, boundaries, chain maps and homotopies without simultaneously transporting degree indices. Addition is its own subtraction. The resulting proof needs two pieces of homological algebra and a careful decision about what to export.

## A precise small interface

Specify a zero, a binary sum, associativity, commutativity, a left unit and the equation saying that every vector added to itself gives zero. These laws describe the additive group we need. Scalar multiplication plays no independent role in our computations. Give the differential d a zero law, an addition law and a proof that applying it twice always gives zero.

The code uses explicit operations. This is intentional. Later we will put two different differentials on very small carriers, and it should be clear from the signature which one a client sees. We permit a common arbitrary universe level for source and target.
-/

section
universe w
variable {X Y Z : Type w}

structure Diff (X : Type w) where
  z : X
  add : X → X → X
  unit : ∀ x, add z x = x
  cancel : ∀ x, add x x = z
  assoc : ∀ x y t, add (add x y) t = add x (add y t)
  comm : ∀ x y, add x y = add y x
  d : X → X
  dz : d z = z
  linear : ∀ x y, d (add x y) = add (d x) (d y)
  square : ∀ x, d (d x) = z

variable (C : Diff X)

/-!
**Lemma 82.1 · A public right unit.** Adding zero on the right in C leaves any vector unchanged.

**Proof.** Exchange the two terms by commutativity, then use the specified left unit. It is worth naming this two-step calculation. Clients will need precisely this orientation after simplifying the homotopy equation.
-/

theorem diffRight (x : X) : C.add x C.z = x := by
  rw [C.comm, C.unit]

/-!
**Lemma 82.2 · Removing the middle.** The sum of x plus y and y plus t equals x plus t.

**Proof.** Associate the outer sum to the right to leave x outside. Reassociate the inner sum in the other direction to put the two occurrences of y next to one another. Cancel them and apply the left unit. The result is the identity required to combine boundary witnesses.
-/

theorem diffMiddle (x y t : X) :
    C.add (C.add x y) (C.add y t) = C.add x t := by
  rw [C.assoc, ← C.assoc y y t, C.cancel, C.unit]

/-!
## A redundant field

A record can contain a law that follows from the others. Sometimes the added field makes every construction more painful. Sometimes it is useful as an explicit signal of which law clients may use. Here we investigate the actual cost of omitting the zero law for a map between two such spaces.

**Exercise 82.3 · Recovering zero.** Let a function f from C to another space B preserve sums. Derive its zero law without using either differential.

**Solution.** Write the source zero as the sum of two copies of the source zero. Apply f, distribute it over the sum and cancel the two identical images in B. In the first step we apply congruence to one equation. A general rewrite of every zero in the goal would obscure which expression we meant to expand.
-/

theorem diffZero (B : Diff Y) (f : X → Y)
    (law : ∀ x y, f (C.add x y) = B.add (f x) (f y)) :
    f C.z = B.z := by
  calc
    f C.z = f (C.add C.z C.z) := congrArg f (C.cancel C.z).symm
    _ = B.add (f C.z) (f C.z) := law _ _
    _ = B.z := B.cancel _

/-!
**Corollary 82.4 · Zero for the differential.** The zero law of the differential has a proof using only the additive laws and its preservation of sums.

**Proof.** Apply the exercise to the differential as a function from C to C with the linearity field. This is a proof of the equation within the displayed structure. To check redundancy, inspect the proof of the exercise as well. It never projects a zero law for a differential. A future author could factor out the additive part and retain this derivation.
-/

theorem diffZeroAgain : C.d C.z = C.z :=
  diffZero C C C.d C.linear

/-!
# 83. Building the quotient once

The cycles are the vectors x with d x equal to zero. A boundary is a vector with a preimage under d. Since the square of d is zero, a boundary is a cycle. The distinction between a vector and a proof that it is a cycle is exactly where a naive comparison of implementations tends to become cumbersome.

Use a subtype for the cycles. Relate two cycles x and y when their sum is a boundary. This encodes the usual difference condition in characteristic two. We will prove that the relation is an equivalence before choosing any representation of the quotient. Each proof describes what to do with a witness that a difference is a boundary.
-/

abbrev Cyc (C : Diff X) := { x : X // C.d x = C.z }

def bdry (C : Diff X) (x : X) : Cyc C :=
  ⟨C.d x, C.square x⟩

def homologous (C : Diff X) (x y : Cyc C) :=
  ∃ t, C.d t = C.add x.val y.val

/-!
**Lemma 83.1 · The zero difference.** Each cycle is homologous to itself.

**Proof.** Use zero as the preimage. Its differential is zero, and the sum of two copies of the same cycle has underlying vector zero as well.
-/

theorem homRefl (x : Cyc C) : homologous C x x := by
  exact ⟨C.z, C.dz.trans (C.cancel _).symm⟩

/-!
**Exercise 83.2 · Turn a comparison around.** Given a witness of homology from x to y, produce one from y to x. Which field removes the need to negate the witness?

**Solution.** Use the same preimage and exchange the summands by commutativity. The choice of sum in the definition makes this possible. Its interpretation as a difference depends on the cancellation law in characteristic two. In a general abelian group, a difference in the other direction has the opposite sign.
-/

theorem homSymm (x y : Cyc C) (h : homologous C x y) :
    homologous C y x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.trans (C.comm _ _)⟩

/-!
**Theorem 83.3 · Composition of witnesses.** If x is homologous to y and y to t, then x is homologous to t.

**Proof.** Add the two preimages. Linearity sends their sum to the sum of the two known differences. Substitution leaves exactly the expression of Lemma 82.2, with the common cycle occurring twice. That lemma supplies the desired difference. Notice that none of these three equivalence proofs had to inspect the evidence of being a cycle. That evidence matters for the space we intend to classify.
-/

theorem homTrans (x y t : Cyc C)
    (h : homologous C x y) (k : homologous C y t) :
    homologous C x t := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  exact ⟨C.add u v, by rw [C.linear, hu, hv, diffMiddle]⟩

/-!
## The equality clients can ask for

Package the relation with its three laws as a setoid. HSpace C will mean the quotient of the cycles by this setoid. We give the projection the name cls. The next theorem is the client-facing description of equality. In particular it does not mention the internal syntax for forming a quotient.
-/

def homSetoid (C : Diff X) : Setoid (Cyc C) where
  r := homologous C
  iseqv := ⟨homRefl C, fun h => homSymm C _ _ h,
    fun h k => homTrans C _ _ _ h k⟩

abbrev HSpace (C : Diff X) := Quotient (homSetoid C)

def cls (C : Diff X) (x : Cyc C) : HSpace C :=
  Quotient.mk (homSetoid C) x

/-!
**Theorem 83.4 · Testing equality of classes.** The classes of x and y are equal precisely when their sum is a boundary.

**Proof.** Exactness of the quotient construction turns equality of the two projected representatives into the defining equivalence. Conversely the quotient identifies representatives related by the setoid. Expanding just the relation gives the stated boundary condition. The two directions are standard properties of the quotient by an equivalence relation.
-/

theorem clsEq (x y : Cyc C) : cls C x = cls C y ↔ homologous C x y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := homSetoid C) h⟩

/-!
**Corollary 83.5 · Boundaries vanish.** The class of the boundary of any vector is the class of the zero cycle.

**Proof.** The vector itself is a preimage of the sum of its boundary and zero, since the right unit reduces the sum to the boundary. Apply the reverse direction of the equality test.
-/

theorem clsBoundary (x : X) :
    cls C (bdry C x) = cls C ⟨C.z, C.dz⟩ := by
  exact (clsEq C _ _).mpr ⟨x, (diffRight C (C.d x)).symm⟩

/-!
# 84. The induced map as a stable interface

A chain map f from C to B preserves sums and commutes with the two differentials. A client wants a map between the homology spaces. There are two possible failures. The function may send a cycle outside the target cycles. Or it may distinguish two representatives that were equal in the source quotient. We keep the corresponding obligations in separate declarations so that an error message indicates which failure occurred.

**Figure 84 · Descending a map.** Moving down takes a cycle to its class. Equality of the two routes is the computation rule that clients should use.
-/

structure Chain (C : Diff X) (B : Diff Y) where
  act : X → Y
  linear : ∀ x y, act (C.add x y) = B.add (act x) (act y)
  square : ∀ x, B.d (act x) = act (C.d x)

variable {C} {B : Diff Y} {E : Diff Z}

/-!
**Lemma 84.1 · Images of cycles.** The image of a cycle under a chain map has zero differential.

**Proof.** Move the target differential through the map by commutation. The source differential of the cycle is zero. Apply Exercise 82.3 to replace the image of zero by the target zero. This last step explains the role of the additive law even in a proof about a single cycle.
-/

theorem cycleImage (f : Chain C B) (x : Cyc C) :
    B.d (f.act x.val) = B.z := by
  rw [f.square, x.property, diffZero C B f.act f.linear]

/-!
We can now package the output cycle. Anyone wanting only a map on cycles may stop here.
-/

def onCycles (f : Chain C B) (x : Cyc C) : Cyc B :=
  ⟨f.act x.val, cycleImage f x⟩

/-!
**Lemma 84.2 · Images of witnesses.** The induced function on cycles preserves homology of representatives.

**Proof.** Let t witness that x and y differ by a boundary. Use f applied to t as the new preimage. Commutation moves its differential back to the source. Replace that differential by the original witness equation, then use additivity to produce exactly the two target terms. This argument needs no choice of canonical representative.
-/

theorem witnessImage (f : Chain C B) (x y : Cyc C)
    (h : homologous C x y) :
    homologous B (onCycles f x) (onCycles f y) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨f.act t, ?_⟩
  rw [f.square, ht, f.linear]
  rfl

/-!
## Descent

Define the induced map by lifting the function which sends x to the class of its image. The quotient eliminator asks for equality of the two output classes on related inputs. Convert the last lemma into that equality by the test of Chapter 83.
-/

def onH (f : Chain C B) : HSpace C → HSpace B :=
  Quotient.lift (fun x => cls B (onCycles f x))
    (fun x y h => (clsEq B _ _).mpr (witnessImage f x y h))

/-!
**Theorem 84.3 · Computation on a representative.** The induced map applied to the class of x gives the class of the cycle obtained by applying f to x.

**Proof.** The quotient lift computes on an explicitly projected cycle by applying its defining function. That function is precisely the right side. The proof reduces by computation today. Publishing a theorem with this name gives future implementations room to prove the same equation in a different way.
-/

theorem onHCls (f : Chain C B) (x : Cyc C) :
    onH f (cls C x) = cls B (onCycles f x) := by
  rfl

/-!
**Exercise 84.4 · Uniqueness for a migration.** Suppose an alternative function on homology satisfies the computation theorem for every cycle. Prove that it is equal to onH f.

**Solution.** By function extensionality take a single argument. Use quotient induction to present this argument as the class of a cycle. Apply the proposed computation theorem, then the reverse of Theorem 84.3. Quotient induction here proves a proposition about every class. It does not select a representative as data for a later algorithm.
-/

theorem onHUnique (f : Chain C B) (g : HSpace C → HSpace B)
    (law : ∀ x, g (cls C x) = cls B (onCycles f x)) :
    g = onH f := by
  funext a
  exact Quotient.inductionOn a (fun x =>
    (law x).trans (onHCls f x).symm)
/-!
# 85. Laws at the point of use

Consider a pipeline with two translation stages. The author of the first stage wants a theorem about a cycle. The author of the second works entirely on homology. How do we prove a law for the whole pipeline without demanding that either author know the other's choice of representation?

Start by implementing identity and composition at the level of chain maps. We will write followed f g for g applied after f. This convention follows execution order. The result type constrains the choice. In particular, when an intermediate space differs from the endpoints, an accidental reversal is caught immediately.
-/

def chainId (C : Diff X) : Chain C C where
  act := id
  linear := fun _ _ => rfl
  square := fun _ => rfl

def followed (f : Chain C B) (g : Chain B E) : Chain C E where
  act := fun x => g.act (f.act x)
  linear := by
    intro x y
    rw [f.linear, g.linear]
  square := by
    intro x
    rw [g.square, f.square]

/-!
**Lemma 85.1 · Cycle composition.** On cycles, the composite acts by applying the two cycle functions successively.

**Proof.** Equality of subtype values reduces to equality of their underlying vectors. There the defining expression for composition computes to the nested application. The two proofs of the cycle equation carry no further data. This reveals a useful place to stop unfolding definitions in a client proof.
-/

theorem onCyclesComp (f : Chain C B) (g : Chain B E) (x : Cyc C) :
    onCycles (followed f g) x = onCycles g (onCycles f x) := by
  apply Subtype.ext
  rfl

/-!
**Theorem 85.2 · The composite on homology.** For every class a, applying the map induced by followed f g to a gives the same class as applying the two induced maps in sequence.

**Proof.** Reduce the proposition to a representative x by quotient induction. Apply the computation law first for the composite, then for f and for g. The two outputs are now classes in the very same space. Rewrite the cycle inside the first class using Lemma 85.1. No use of the implementation of the quotient lift remains in this proof.
-/

theorem onHComp (f : Chain C B) (g : Chain B E) (a : HSpace C) :
    onH (followed f g) a = onH g (onH f a) := by
  induction a using Quotient.inductionOn with
  | _ x =>
    change onH _ (cls C x) = onH g (onH f (cls C x))
    rw [onHCls, onHCls, onHCls, onCyclesComp]

/-!
**Exercise 85.3 · Identity without quotient induction.** Prove that the map induced by the identity is the identity function. Use uniqueness of descent to avoid a fresh induction.

**Solution.** Present the ordinary identity function as a candidate for the lift of chainId. On the class of x it returns the same class. Taking the image cycle under the identity leaves the underlying vector unchanged and hence the same subtype element. Thus the computation equation holds by reduction. The uniqueness theorem returns the equality in the opposite direction, so reverse it.
-/

theorem onHId (C : Diff X) : onH (chainId C) = id := by
  exact (onHUnique (chainId C) id (fun _ => rfl)).symm

/-!
## Square tests for a port

A user now has two ways to reach E. One passes through B and one uses a direct transformation h. It is often cheaper to compare the vectors on cycles than to prove equality of the two chain maps on all inputs.

**Corollary 85.4 · Commutativity on a generating family.** Suppose that g applied to f agrees with h on the underlying vectors of all cycles. Then the route through the two induced maps agrees on every class with the direct induced map.

**Proof.** Combine the two stages by the composition theorem. Show that the induced composite is a candidate for the lift of h. On an input cycle the composite yields a class whose representative has the prescribed vector. Subtype extensionality identifies it with the image cycle for h. Uniqueness of descent gives equality of functions. Apply this equality at the specified class.
-/

theorem onHSquare (f : Chain C B) (g : Chain B E) (h : Chain C E)
    (law : ∀ x : Cyc C, g.act (f.act x.val) = h.act x.val)
    (a : HSpace C) : onH g (onH f a) = onH h a := by
  rw [← onHComp]
  have eq : onH (followed f g) = onH h := by
    apply onHUnique
    intro x
    rw [onHCls]
    exact congrArg (cls E) (Subtype.ext (law x))
  exact congrFun eq a

/-!
# 86. A comparison up to homotopy

The previous square test required literal equality on cycles. In a compression algorithm a cycle may reappear with a boundary added. Requiring literal equality there would reject a correct implementation. Let us weaken the comparison while retaining exactly the conclusion about the induced functions.

For chain maps f and g, a chain homotopy in this one-periodic setting is an additive function s with the following property. For every x the sum of f x and g x equals the differential of s x plus s applied to the differential of x. With signs present one would write a difference on the left. The ungraded notation here exploits the chosen field and period.

What should the proof use? On a cycle the second term on the right vanishes. Thus it suffices to know what s does to zero. We first export this argument with minimal assumptions. Then we show that the familiar homotopy data suffice.
-/

structure Deform (f g : Chain C B) where
  s : X → Y
  linear : ∀ x y, s (C.add x y) = B.add (s x) (s y)
  law : ∀ x, B.add (f.act x) (g.act x) =
    B.add (B.d (s x)) (s (C.d x))

/-!
**Lemma 86.1 · Witness at a cycle.** Assume the homotopy equation and that s sends zero to zero. The two image cycles of any cycle x are homologous.

**Proof.** Use s applied to the underlying vector of x as the preimage. On the proposed difference of images substitute the homotopy equation. Replace the differential of x by zero, s of zero by zero and finally apply the right unit law. This yields exactly the differential of the proposed preimage.
-/

theorem deformCycle (f g : Chain C B) (s : X → Y)
    (zero : s C.z = B.z)
    (law : ∀ x, B.add (f.act x) (g.act x) =
      B.add (B.d (s x)) (s (C.d x))) (x : Cyc C) :
    homologous B (onCycles f x) (onCycles g x) := by
  refine ⟨s x.val, ?_⟩
  change B.d (s x.val) = B.add (f.act x.val) (g.act x.val)
  rw [law, x.property, zero, diffRight]

/-!
**Theorem 86.2 · Homotopy invariance.** Two chain maps joined by a deformation induce equal functions on homology.

**Proof.** Use the induced function for f as a candidate for g. Apply the computation law for f. By the equality test for classes, the remaining obligation is a boundary witness between the two image cycles. Lemma 86.1 supplies that witness. Its zero premise follows from additivity of the deformation by Exercise 82.3. Uniqueness then identifies the two functions.
-/

theorem invariantH (f g : Chain C B) (h : Deform f g) :
    onH f = onH g := by
  apply onHUnique
  intro x
  rw [onHCls]
  exact (clsEq B _ _).mpr
    (deformCycle f g h.s (diffZero C B h.s h.linear) h.law x)

/-!
## The actual migration contract

Suppose a new implementation offers a compressor f and a decoder g. If applying the compressor followed by the decoder is homotopic to the old identity, then every old homology client can recover its input class. Recovering every new class requires a second argument in the other order.

**Corollary 86.3 · A round trip.** A deformation from followed f g to the identity on C makes the map induced by g a left inverse to that induced by f.

**Proof.** Take any class and collapse the two computations to one by composition. The supplied deformation changes that induced function to the induced identity. The identity theorem returns the original class.
-/

theorem recoverClass (f : Chain C B) (g : Chain B C)
    (h : Deform (followed f g) (chainId C)) :
    Function.LeftInverse (onH g) (onH f) := by
  intro a
  rw [← onHComp, invariantH _ _ h, onHId]
  rfl

/-!
**Exercise 86.4 · Detecting loss.** Under the assumptions of the round trip, show that equality of compressed classes implies equality of the originals. Give the proof by an explicit chain of equalities.

**Solution.** Travel from the first original to its decoded compression by reversing the round-trip law. Apply the decoder to the assumed equality of compressed classes. Travel from the second decoded compression to the second original by the forward round-trip law. No recovery law on the new space was required.
-/

theorem noLoss (f : Chain C B) (g : Chain B C)
    (h : Deform (followed f g) (chainId C)) (a b : HSpace C)
    (eq : onH f a = onH f b) : a = b := by
  have back := recoverClass f g h
  exact (back a).symm.trans ((congrArg (onH g) eq).trans (back b))

/-!
# 87. A redundant pair of coordinates

The old implementation stores a triple of bits written in the order a, b, c. Its differential sends that triple to b, zero, zero. The new implementation stores only c and has zero differential. A cycle in the old space is forced to have b zero. The first coordinate can still change, but a boundary changes exactly that coordinate. This is the reason to try discarding both a and b.

Use false to denote zero and true to denote one. The sum is exclusive disjunction. The next definitions implement the two spaces and their comparison maps. The explicit coordinates let us see which equalities reduce and which need Boolean laws.
-/

abbrev Triple := Bool × Bool × Bool

def wide : Diff Triple where
  z := (false, false, false)
  add x y := (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2)
  unit := by intro x; simp
  cancel := by intro x; simp
  assoc := by intro x y z; simp only [Bool.xor_assoc]
  comm := by intro x y; simp only [Bool.xor_comm]
  d x := (x.2.1, false, false)
  dz := rfl
  linear := by intro x y; rfl
  square := fun _ => rfl

def thin : Diff Bool where
  z := false
  add := Bool.xor
  unit := Bool.false_xor
  cancel := Bool.xor_self
  assoc := Bool.xor_assoc
  comm := Bool.xor_comm
  d := fun _ => false
  dz := rfl
  linear := fun _ _ => rfl
  square := fun _ => rfl

def packH : Chain wide thin where
  act x := x.2.2
  linear := fun _ _ => rfl
  square := fun _ => rfl

def unpackH : Chain thin wide where
  act c := (false, false, c)
  linear := fun _ _ => rfl
  square := fun _ => rfl

/-!
**Lemma 87.1 · Locating the cycles.** A triple has zero differential precisely when its second bit is false.

**Proof.** Apply the first projection to the equation saying that the output is the zero triple. It reads exactly the second bit of the input. Conversely, replace that bit by false in the formula for the differential. The other two outputs are already false.
-/

theorem wideCycle (x : Triple) : wide.d x = wide.z ↔ x.2.1 = false := by
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro h
    change (x.2.1, false, false) = (false, false, false)
    rw [h]

/-!
**Proposition 87.2 · A boundary test.** A triple is a boundary exactly when both its second and its third bits are false.

**Proof.** The last two components of a differential are always false. In the other direction set the second bit of the preimage equal to the desired first bit and both its other bits to false. Apply the differential and use the two given equations.
-/

theorem wideBoundary (x : Triple) :
    (∃ y, wide.d y = x) ↔ x.2.1 = false ∧ x.2.2 = false := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, k⟩
    refine ⟨(false, x.1, false), ?_⟩
    change (x.1, false, false) = x
    exact Prod.ext rfl (Prod.ext h.symm k.symm)

/-!
**Exercise 87.3 · A broken client.** Exhibit a cycle whose first bit changes under compression followed by decoding. Show at the same time that its class is zero.

**Solution.** Use the cycle with just its first bit set. It is the boundary of the triple with just the second bit set, so its class vanishes by Corollary 83.5. Its last bit is zero. The decoder therefore produces the all-zero triple. The client that reports a first bit can distinguish these two outcomes.
-/

theorem firstBit :
    ∃ x : Cyc wide,
      (unpackH.act (packH.act x.val)).1 ≠ x.val.1 ∧
      cls wide x = cls wide ⟨wide.z, wide.dz⟩ := by
  let t : Triple := (false, true, false)
  exact ⟨bdry wide t, by decide, clsBoundary wide t⟩

/-!
**Example 87.4 · The easy direction.** Compressing a decoded bit recovers that bit exactly.

**Proof.** The decoder stores its input as the last coordinate. The compressor reads that coordinate. Both definitions compute without a case split.
-/

theorem packAfter (c : Bool) : packH.act (unpackH.act c) = c := rfl
/-!
# 88. Constructing the missing homotopy

One round trip is strict. The other sends a triple to the triple with the same last coordinate and zeros elsewhere. How did we discover a homotopy for this operation? Add the old triple to the reconstructed triple. The defect is the vector with coordinates a, b, zero. Part of this defect can be produced by a differential, but its second coordinate cannot. We must use both terms of the homotopy equation.

**Figure 88 · Two round trips.** The thin round trip is strict on bits. The wide round trip becomes the identity on classes by a homotopy.

The differential can produce a in the first coordinate only by reading a from the second coordinate of its argument. This suggests sending the first coordinate to the second and turning off the others. Applying this proposed function to the differential produces b in the second coordinate. These two observations account for the entire defect.
-/

def slide (x : Triple) : Triple := (false, x.1, false)

/-!
**Lemma 88.1 · Splitting the defect.** For each triple x, the sum of its decoded compression and x equals the sum of the differential of slide x and slide applied to its differential.

**Proof.** Write x as a, b, c. On the left, add zero, zero, c to a, b, c. The copies of c cancel. On the right, the two summands are a, zero, zero and zero, b, zero. The unit laws give the same triple on both sides. A coordinate calculation is preferable here to a proof by enumeration. It shows how the choice of the slide followed from the defect.
-/

theorem slideLaw (x : Triple) :
    wide.add (unpackH.act (packH.act x)) x =
      wide.add (wide.d (slide x)) (slide (wide.d x)) := by
  rcases x with ⟨a, b, c⟩
  change (false ^^ a, false ^^ b, c ^^ c) =
    (a ^^ false, false ^^ b, false ^^ false)
  simp

/-!
**Exercise 88.2 · Completing the witness.** Prove that slide preserves addition. Use this proof and the defect equation to package the deformation required by Corollary 86.3.

**Solution.** Only the second output reads any data. On each side of additivity this output is the exclusive disjunction of the two first inputs. Each other output is false, since adding two false bits gives false. This is a definitional calculation. The remaining field of the record is Lemma 88.1 with the composite and the identity expanded.
-/

theorem slideAdd (x y : Triple) :
    slide (wide.add x y) = wide.add (slide x) (slide y) := by
  rfl

/-!
The record stores the function as well as the two proofs. Keeping it as data gives a client access to the specific witness in any later calculation.
-/

def contractPair : Deform (followed packH unpackH) (chainId wide) :=
  ⟨slide, slideAdd, slideLaw⟩

/-!
**Theorem 88.3 · The migration.** The compression and decoding maps on homology are inverses in both orders.

**Proof.** For the decoder after the compressor, apply the round-trip theorem to contractPair. For the other order apply the square test of Corollary 85.4 using the identity as the direct route and the strict equality of Example 87.4 on cycles. Finally the identity on chains induces the identity on classes. The asymmetry of this proof is valuable documentation. Only one direction requires an argument about homotopy.
-/

theorem migration :
    Function.LeftInverse (onH unpackH) (onH packH) ∧
    Function.LeftInverse (onH packH) (onH unpackH) := by
  refine ⟨recoverClass packH unpackH contractPair, ?_⟩
  intro a
  have eq := onHSquare unpackH packH (chainId thin)
    (fun x => packAfter x.val) a
  rw [onHId] at eq
  exact eq

/-!
## A test that would have been too strong

Suppose a reviewer demanded that the composite act as identity on cycles. The example of the first bit already refutes that requirement. A different reviewer wants only an inverse on the set of classes, which the last theorem provides. Deciding between them depends on how a client constructs its output. An optimization preserving every homology-class input need not preserve a diagnostic that reports how an input was represented.

**Corollary 88.4 · A translated observer.** Given any function k on old classes, define its new implementation by first decoding a new class and then applying k. On every compressed old class it returns the old answer.

**Proof.** Apply congruence for k to the first round-trip equality of the migration theorem. No property of the return type and no algebraic property of k is needed.
-/

theorem translated {T : Type} (k : HSpace wide → T) (a : HSpace wide) :
    k (onH unpackH (onH packH a)) = k a :=
  congrArg k (migration.1 a)

/-!
# 89. Evaluating a client request

The application team wants a one-bit display for each old class. The proposed bit is the final coordinate of a representative. We will show that this bit gives a complete invariant. Then we will review an alternative request for the first coordinate. These are tests of the proposed public interface, independent of how the compressor happens to be implemented.

**Lemma 89.1 · What a class remembers.** Two wide cycles are homologous if and only if their last bits agree.

**Proof.** Apply the boundary test to their sum. The second bit of each cycle is zero by Lemma 87.1, so the second bit condition is automatic. The third condition says that exclusive disjunction of the last bits is false. Two Booleans have this property precisely when equal, as inspection of their four possible ordered pairs shows.
-/

theorem bitTest (x y : Cyc wide) :
    homologous wide x y ↔ x.val.2.2 = y.val.2.2 := by
  unfold homologous
  rw [wideBoundary]
  change ((x.val.2.1 ^^ y.val.2.1) = false ∧
    (x.val.2.2 ^^ y.val.2.2) = false) ↔ _
  rw [(wideCycle _).mp x.property, (wideCycle _).mp y.property]
  cases x.val.2.2 <;> cases y.val.2.2 <;> decide

/-!
## A direct implementation

We could use the compressor and inspect the resulting thin class. Instead we give a direct implementation. The only evidence needed by the quotient eliminator is the forward implication of the test above. For the inverse construct the cycle whose only possible nonzero bit is the requested final bit.
-/

def readBit : HSpace wide → Bool :=
  Quotient.lift (fun x : Cyc wide => x.val.2.2)
    (fun x y h => (bitTest x y).mp h)

def writeBit (c : Bool) : HSpace wide :=
  cls wide ⟨(false, false, c), rfl⟩

/-!
**Theorem 89.2 · A direct classifier.** The bit display and the class constructor are inverse functions.

**Proof.** Reading the class just constructed computes to its specified bit. In the other order reduce the class to a representative x. The reconstructed cycle has the same last bit as x by construction. Apply the reverse implication of Lemma 89.1 and then the equality test on the quotient. This does not require that the cycle reconstructed from x have the same first bit.
-/

theorem classifyBit :
    Function.LeftInverse readBit writeBit ∧
    Function.LeftInverse writeBit readBit := by
  refine ⟨fun _ => rfl, ?_⟩
  intro a
  induction a using Quotient.inductionOn with
  | _ x =>
    let y : Cyc wide := ⟨(false, false, x.val.2.2), rfl⟩
    exact (clsEq wide y x).mpr ((bitTest y x).mpr rfl)

/-!
**Exercise 89.3 · Declining a specification.** Show that no Boolean function on the old homology space can return the first coordinate for every choice of representative.

**Solution.** Use the boundary of the triple with only its second bit set. It has first bit true and its class is zero. The zero cycle has first bit false. Evaluate a proposed function on the equality of these classes and use both of its required computation equations. This yields equality of the two distinct Booleans. In particular the original request was already inconsistent at the level of classes before any migration.
-/

theorem impossibleDisplay :
    ¬ ∃ k : HSpace wide → Bool, ∀ x : Cyc wide,
      k (cls wide x) = x.val.1 := by
  rintro ⟨k, law⟩
  have eq := congrArg k (clsBoundary wide (false, true, false))
  rw [law, law] at eq
  exact Bool.false_ne_true eq.symm

/-!
**Exercise 89.4 · A complete test suite.** Two observers on wide homology with any common return type agree on writeBit false and writeBit true. Show that they agree on all inputs.

**Solution.** Apply extensionality and replace an arbitrary input by the result of writing its own display bit. The second inverse law justifies the replacement at both occurrences. Split on the bit. Each resulting goal is one of the two supplied tests. This is a completeness argument for a finite family of tests. Most examples of testing earlier in the book had a narrower purpose, namely finding a defect.
-/

theorem twoTests {T : Type} (f g : HSpace wide → T)
    (lo : f (writeBit false) = g (writeBit false))
    (hi : f (writeBit true) = g (writeBit true)) : f = g := by
  funext a
  rw [← classifyBit.2 a]
  cases readBit a
  · exact lo
  · exact hi

end

/-!
## What goes into the change request

A useful migration note lists the abstract input, the promised observation and the conversion in each direction. For this project the input is a class of cycles and the promise is equality of the returned value on corresponding classes. Theorem 88.3 supplies the conversions and Corollary 88.4 their consequence for observers. Theorem 89.2 gives an independent way to test the result. The two impossible first-bit specifications identify clients requiring a different interface.

The first eighteen chapters now have a concrete application. A maintainer can use equality of the translated observer as the comparison at a stop. To apply the verified cut theorem, downstream declarations must respect that comparison. A client inspecting the internal first coordinate fails exactly that obligation. The next laboratory tracks the analogous distinction between two clients at the level of Lean source files.
-/

/-!
# 90. A diamond of Lean imports

A change in the bottom module of a library breaks exactly one of two clients. A maintainer asks why the build system selected one client to rebuild and skipped the other. That question already assumes a diagnosis. Both clients may have been rebuilt, with one proof surviving and the other failing. In this lab we will see how to distinguish those possibilities.

**Figure 90 · An import diamond.** Follow the arrows from the root to its imports. Both branches read the step module. The repeated prefix F24Lab is suppressed on the three imported names.

The companion Lake project has four source files and no external package dependencies. With the Lean 4.36.0 toolchain installed, the experiment can run offline. Work on a copy of the project in a directory of its own. The file named lean-toolchain selects that version. The Lake configuration defines a library named F24Lab and makes it the default target. For this experiment there is no executable to run. Our product is a collection of checked declarations.

## Reading the four files

The module F24Lab.Step defines an operation on natural numbers and proves its public equation. Two modules import it directly. F24Lab.Twice computes the effect of applying the operation twice. F24Lab.Pair computes the sum of two separate outputs. The top module F24Lab imports both clients. Its conclusion uses one theorem from each. The two paths from the top to the common dependency form the import diamond.

When drawing this graph put an arrow from an importer to an imported module. We will model only the four explicit internal imports. Toolchain files, configuration and the language's implicit environment are outside this small graph. Write root, twice, pair and base for its four vertices.
-/

section

inductive LabPart where
  | root
  | twice
  | pair
  | base

def labImports : LabPart → LabPart → Prop
  | .root, .twice => True
  | .root, .pair => True
  | .twice, .base => True
  | .pair, .base => True
  | _, _ => False

def labLevel : LabPart → Nat
  | .base => 0
  | .twice => 1
  | .pair => 1
  | .root => 2

/-!
**Proposition 90.1 · Levels in the project.** Every modeled direct import decreases the level by exactly one.

**Proof.** Inspect the possible ordered pairs. For the two imports from the root the levels are two and one. For the two imports into the base the levels are one and zero. At every remaining pair the import hypothesis is impossible. The Lean proof enumerates the two vertices independently and simplifies the resulting finite table.
-/

theorem labLevels (x y : LabPart) (h : labImports x y) :
    labLevel x = labLevel y + 1 := by
  cases x <;> cases y <;> simp_all [labImports, labLevel]

/-!
## Taking the baseline

From the directory containing lakefile.toml run lake build in a fresh copy with no previous build directory. Then issue the same command without editing anything. On the tested Windows installation with Lean 4.36.0, the first run reported that Step, Twice, Pair and the root had been built. The second reported success without any individual module build messages. Both invocations completed successfully. These are observations of the default log, which does not enumerate every internal operation performed during a build.

The first change is deliberately small. In Twice add a theorem named exampleFive showing that applying the operation twice to three returns five. Supply the proof by specializing doubleStep at three. Leave the other three files alone and run lake build again. In the experiment the individual build messages now named Twice and the root. The first version of Step computes by adding one on the right, so this example requires no change of the existing interface.

**Exercise 90.2 · Predicting a local change.** Consider the predicate selecting Twice itself and every one of its direct importers. Identify the selected modules. Prove that this predicate is already closed under passing to further importers. What part of this calculation depends on the observed build log?

**Solution.** The only direct importer of Twice is the root. The root has no importer in the four-node graph, so the two-element set is closed. In the formal calculation define the set explicitly, first prove the characterization by direct imports and then check closure on every possible edge. None of this graph calculation uses the log. The reported modules for the local edit happen to agree with the prediction.
-/

theorem labLocal :
    let s := fun x : LabPart => x = .twice ∨ x = .root
    (∀ x, s x ↔ x = .twice ∨ labImports x .twice) ∧
      ∀ x y, labImports x y → s y → s x := by
  intro s
  constructor
  · intro x
    cases x <;> simp [s, labImports]
  · intro x y
    cases x <;> cases y <;> simp [s, labImports]

/-!
The relevant control in this experiment is the successful repeated build before the edit. Starting with an empty build directory on every trial would answer the question of whether the project builds from scratch. It would give little information about which changes trigger fresh work in an existing checkout. Keep the directory for the next trial as well.
-/

/-!
# 91. A successful rebuild and a failed proof

Keep the example from the previous trial. Open the base file and examine two different promises it currently makes to its users. Its definition computes the next number by adding one on the right. Its public theorem asserts that the result equals the original number plus one. The second promise can be kept even if we change the first.

To reproduce the calculation within this chapter, give the two implementations separate names. In the actual experiment the public name step stays fixed and the implementation is replaced in place. We will use old and revised to distinguish the versions while reasoning about them simultaneously.
-/

def labOld (n : Nat) : Nat := n + 1

def labRevised (n : Nat) : Nat := 1 + n

/-!
**Lemma 91.1 · Same public answer.** At every n the revised implementation equals the old implementation. In particular it still returns n plus one.

**Proof.** Unfold the two definitions. The equation is commutativity of addition at one and n. The standard natural number theorem supplies exactly this equality. A new proof of the public equation can therefore keep its original statement word for word.
-/

theorem labSpec (n : Nat) : labRevised n = n + 1 := by
  exact Nat.add_comm 1 n

/-!
**Example 91.2 · A reduction in the initial release.** Two calls of the old operation reduce to the expression n plus two, even with n left as a variable.

**Proof.** Natural number addition in this expression computes by recursion on the second input. Both additions by one expose a successor. Adding two to n also exposes two successors of n. Since the expressions have the same reduced form, reflexivity closes the equality. This is the method used in the original Twice module.
-/

theorem labInitial (n : Nat) : labOld (labOld n) = n + 2 := by
  rfl

/-!
## Keeping the statement and changing the computation

In the copy of F24Lab.Step replace the body of step by one plus n. Keep the public equation and prove it by commutativity as in Lemma 91.1. Make both changes before building, so that the base still supplies the same proved statement. Run lake build from the project directory.

The base built successfully. The build of Twice failed at the reflexivity proof of doubleStep. Lean reported that the double application and n plus two were not definitionally equal. The same invocation reported a successful build of Pair. The full command returned failure. As a separate check the command lake build F24Lab.Pair then succeeded. Thus the sibling was both selected and successfully checked. It had used the public equation instead of depending on reduction of the definition.

Why did the first proof fail? With a variable n, the inner addition of one and n cannot decide whether its second argument is zero or a successor. The outer application also waits on that expression. The right side, n plus two, can expose its two successors immediately. A theorem proving equality of the answers does not make their computation rules identical.

## Testing the diagnosis

**Exercise 91.3 · A misleading closed example.** Show by reflexivity that the revised operation applied twice to three gives five. Then prove the revised double application law at arbitrary n using the public equation. Explain how the concrete example could pass while the generic proof failed.

**Solution.** With three supplied, all the recursive calls have known numerical arguments, so the left side computes to five. For the variable statement rewrite the outer call by the public equation, then rewrite the inner call by the same equation. The resulting two additions by one reduce to addition by two, just as in the initial version. The argument for a closed numeral no longer has the blocked computation that caused the failure at a variable.
-/

theorem labNumeral :
    labRevised (labRevised 3) = 5 ∧
      ∀ n, labRevised (labRevised n) = n + 2 := by
  constructor
  · rfl
  · intro n
    rw [labSpec, labSpec]

/-!
**Proposition 91.4 · The surviving sibling.** For any m and n the sum of the two revised outputs equals the sum of the inputs plus two.

**Proof.** Apply the equation once to each output. The two additions of one then contribute two in total by associativity and commutativity of addition. The arithmetic tactic in the listing works only after we have exposed these additions. The proof strategy can be replayed with any other implementation providing the same equation.
-/

theorem labPair (m n : Nat) :
    labRevised m + labRevised n = m + n + 2 := by
  rw [labSpec, labSpec]
  omega

/-!
The miniature project deliberately exposes the difference between two notions of compatibility. The old public equation remains provable and every call returns the same mathematical answer. Yet some old proof scripts require repair. A successful compilation of the base alone would have concealed this maintenance cost.
-/

/-!
# 92. Repairing the client and checking the root

The error points to the reflexivity proof in Twice. We could revert the base edit, or try to force more computation in that client. A longer-lived repair is to make the client name the property it actually needs. Rewrite both applications using the public equation. This works with either implementation because the two proofs of that theorem have the same type.

In the experimental copy, replace only the proof of doubleStep with the two rewrites of Exercise 91.3, using the theorem from the Step module as in the companion project instructions. Keep the new base and the example from Chapter 90. Run lake build. This time the messages named Twice and the root as built, and the full build succeeded. The three trials have separated a local addition, a change of computation and a repair of a dependent proof.

## Quantifying over future implementations

To make the intended abstraction explicit, abstract over a function f together with its public law. The root conclusion adds the answer from Twice to the answer from Pair. The two branches can be linked without knowing the body of f.

**Theorem 92.1 · The root contract.** Suppose f sends each natural number n to n plus one. For any m and n, add the result of applying f twice to n to the sum of the single outputs at m and n. The total is (n + 2) + (m + n + 2).

**Proof.** For the first contribution rewrite the outside application by the law and then rewrite the inside application by the same law. Two increments give n plus two. For the second contribution rewrite each application once and collect increments, obtaining the input sum plus two. Substitute both contributions into the proposed total. The linked proof has no need to inspect the implementation of f.
-/

theorem labContract (f : Nat → Nat) (law : ∀ n, f n = n + 1)
    (m n : Nat) :
    f (f n) + (f m + f n) = (n + 2) + (m + n + 2) := by
  have twice : f (f n) = n + 2 := by rw [law, law]
  have pair : f m + f n = m + n + 2 := by
    rw [law, law]
    omega
  rw [twice, pair]

/-!
## How sensitive are the two clients?

Imagine losing the base specification during a migration and attempting to recover it from the client statements. Twice alone constrains the composition of f with itself. There might be another function that also advances the state by two on every second call. A way to look for it is to separate even and odd states and let an excessive first step compensate for a retreat on the next one.

Define an alternate operation. From an even state advance three. From an odd state go back one. An odd natural number is positive, so the subtraction in the second instruction is exact.
-/

def labDetour (n : Nat) : Nat :=
  if n % 2 = 0 then n + 3 else n - 1

/-!
**Counterexample 92.2 · Passing just Twice.** The alternate operation satisfies the entire conclusion of Twice at every starting point, yet violates the original specification already at zero.

**Proof.** An even input n goes to n plus three, which is odd. The next step subtracts one and reaches n plus two. An odd input first goes to the preceding even number, so the next step adds three and again reaches n plus two. At zero the first step produces three instead of one. The proof splits the two parity tests and uses arithmetic to eliminate inconsistent cases.
-/

theorem labOther :
    (∀ n, labDetour (labDetour n) = n + 2) ∧ labDetour 0 ≠ 1 := by
  constructor
  · intro n
    unfold labDetour
    split <;> split <;> omega
  · decide

/-!
**Exercise 92.3 · Can Pair recover the law?** Assume only that for all m and n the sum of f m and f n equals m plus n plus two. Prove the original base specification. How many distinct arguments are needed in each specialization of this family of tests?

**Solution.** Use the same input n in both positions. The resulting equation identifies twice f n with twice the successor of n. Cancelling two in the natural numbers gives the desired equation. One distinct argument per specialization suffices, although the proof still needs such a test for every n. The alternate operation from the counterexample must therefore fail at least one of the pair tests.
-/

theorem labRecover (f : Nat → Nat)
    (h : ∀ m n, f m + f n = m + n + 2) :
    ∀ n, f n = n + 1 := by
  intro n
  have twice := h n n
  omega

/-!
## Evidence for a release

After a successful build, a small probe importing F24Lab can ask for the types of both client results and the axiom dependencies of F24Lab.combined. The companion instructions give the commands. The probe on both the original and repaired copies reported propext and Quot.sound for the combined theorem. The client statements were unchanged. The test for the whole project is still essential because the probe is meaningful only for the revision whose compiled modules it imports.

The import diamond and the probes answer different questions. The diamond predicts which clients might need attention after an edit. The build tells us which files checked in the tested setup. The mathematical comparisons show why one public equation suffices for both clients and why checking only repeated application could miss a change of meaning. A useful maintenance report keeps all three pieces of evidence.
-/

end

/-!
# 93. When a definition is the deliverable

A request to formalize a definition sounds like an afternoon of typing. The project described by Kevin Buzzard, Johan Commelin and Patrick Massot in [Formalising perfectoid spaces](https://arxiv.org/abs/1910.12320) supplies a useful corrective. To reach their definition, the authors had to supply considerable infrastructure in algebra, geometry and topology. Their paper treats this as a different test of a proof assistant from a long argument about elementary objects. Read Sections 8.3 and 8.4 in particular for the interaction between mathematical presentation and the definitions actually available in the library.

Consider the outline on the [project page](https://leanprover-community.github.io/lean-perfectoid-spaces/). There is an ambient kind of space. At each point one asks for a suitable open neighborhood, a local model of a specified kind and a comparison of the neighborhood with the model. Membership of the original point in that neighborhood is essential. The comparison has to respect structure. An arbitrary bijection of underlying sets could miss the mathematics entirely.

## A model of the planning problem

We will study this logical shape in isolation. Let X be a type of points, U a type of regions and M a type of models. The predicate inside states incidence. The predicate allowed selects the permitted models. The predicate fits packages all the required comparison data as a proposition. In the example motivating this chapter, even stating fits may involve more prior theory than the local quantifier itself.

The type U can already restrict which regions are admissible. For instance it might consist of open subsets with their proofs of openness. If we replace U by all subsets we will have to restore that requirement in some predicate. Such a shift from a type to a proposition is a common source of errors in moving a paper definition into a library.
-/

section
variable {X U M N : Type}

def Modeled (inside : X → U → Prop) (allowed : M → Prop)
    (fits : U → M → Prop) :=
  ∀ x, ∃ u m, inside x u ∧ allowed m ∧ fits u m

/-!
**Theorem 93.1 · Replacing a library of models.** Suppose each allowed model fitting a region can be replaced by some new allowed model fitting that same region. If every point has a suitable local presentation with the old models, it has one with the new models.

**Proof.** Choose a point and unpack its old witnesses. Apply replacement at precisely the chosen region and old model. Pair the returned model and its two qualifications with the unchanged incidence proof. There is no need to define a single translation on the entire type of old models. Existence under the local hypotheses suffices.
-/

theorem replaceModels {i : X → U → Prop} {a : M → Prop}
    {b : N → Prop} {f : U → M → Prop} {g : U → N → Prop}
    (change : ∀ u m, a m → f u m → ∃ n, b n ∧ g u n)
    (old : Modeled i a f) : Modeled i b g := by
  intro x
  obtain ⟨u, m, mem, ok, matchOld⟩ := old x
  obtain ⟨n, okNew, matchNew⟩ := change u m ok matchOld
  exact ⟨u, n, mem, okNew, matchNew⟩

/-!
**Exercise 93.2 · A refinement rather than a translation.** Sometimes replacement requires shrinking the region around the chosen point. State and prove the corresponding rule. Include a condition in the hypothesis that ensures the point survives the change.

**Solution.** Give the replacement operation both x and u, evidence that x is in u and the qualifications of the old model. Ask it for a new region contained in u, evidence that x lies in that new region and a suitable new model. Apply it to the old witnesses at x. Retain the new incidence and model evidence. The containment field can be discarded when proving the bare conclusion. A client studying restriction maps might need to keep it.
-/

theorem refineModels {i : X → U → Prop} {a : M → Prop}
    {b : N → Prop} {f : U → M → Prop} {g : U → N → Prop}
    (change : ∀ x u m, i x u → a m → f u m →
      ∃ v n, (∀ y, i y v → i y u) ∧ i x v ∧ b n ∧ g v n)
    (old : Modeled i a f) : Modeled i b g := by
  intro x
  obtain ⟨u, m, mem, ok, fit⟩ := old x
  obtain ⟨v, n, _, inc, good⟩ := change x u m mem ok fit
  exact ⟨v, n, inc, good⟩

/-!
**Counterexample 93.3 · Moving the quantifier.** A presentation at every point need not give a single model that works at every point, even if its region may vary.

**Proof.** Use Booleans for all three types. Incidence is equality and fitting is equality. Permit both models. Each point supplies itself twice. A common model would have to equal false by the presentation at false and true by the presentation at true. The resulting equality is absurd.
-/

theorem noGlobalModel :
    Modeled (fun x u : Bool => x = u) (fun _ => True)
      (fun u m : Bool => u = m) ∧
    ¬ ∃ m : Bool, ∀ x : Bool, ∃ u, x = u ∧ u = m := by
  constructor
  · exact fun x => ⟨x, x, rfl, trivial, rfl⟩
  · rintro ⟨m, all⟩
    obtain ⟨_, h, k⟩ := all false
    obtain ⟨_, p, q⟩ := all true
    exact Bool.false_ne_true ((h.trans k).trans (p.trans q).symm)

end

/-!
## A definition review

A review of this model should mark several empty boxes. We have given no topology, no structure sheaf and no comparison isomorphism. Supplying them is the substantial mathematical project described by the authors. The abstraction lets us test the position of quantifiers without claiming any formal result about perfectoid spaces. In a blueprint, place the precise interpretation of each argument beside the corresponding formal name. Attach evidence for any change of definition and label explicitly which direction of comparison has been established.

# 94. Reading a milestone theorem

The [completion report of the Liquid Tensor Experiment](https://leanprover-community.github.io/blog/posts/lte-final/) records the verification of a theorem about liquid vector spaces in July 2022. The community report puts a mathematical statement beside a Lean formulation. That juxtaposition is valuable for practice in auditing signatures. The notation in the historical report belongs to its original environment.

The statement involves parameters with strict inequalities and an upper bound, a profinite set and a space with a specified structure. The conclusion is a vanishing statement for Ext in every positive degree. The Lean statement presents the conclusion by an isomorphism with a zero object. Three review questions arise immediately. Where are the inequalities carried? Which ambient category supplies the zero object? Does the index include zero?

A reader from A10 may be used to saying that a group vanishes when it is trivial. In a category one often asks for an isomorphism with a chosen zero object. Until the environment and the representations have been fixed, replacing that isomorphism by literal equality of objects would impose an additional requirement. Chapters 83 through 89 gave us experience with a related distinction on classes.

## Testing the index before building the objects

Write V n for a desired property at degree n. A team that stores degree n + 1 under index n must provide the two translations below. This exercise deliberately removes Ext and the ambient category. Any error it catches is an indexing error that would persist even after the difficult mathematics had been supplied.
-/

def PositiveDegrees (V : Nat → Prop) := ∀ n, 0 < n → V n

/-!
**Proposition 94.1 · Shifting the degree.** A property holds in all strictly positive natural degrees if and only if it holds at the successor of every natural number.

**Proof.** From the positive-degree theorem specialize to each successor, which is positive. Conversely, split a positive input into zero or a successor. Strict positivity rules out zero. Apply the given theorem at the predecessor in the remaining case. This presents the positivity condition in two forms without losing a boundary case.
-/

theorem shiftDegree (V : Nat → Prop) :
    PositiveDegrees V ↔ ∀ n, V (n+1) := by
  constructor
  · exact fun h n => h (n+1) (Nat.zero_lt_succ n)
  · intro h n pos
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 pos)
    | succ n => exact h n

/-!
**Exercise 94.2 · An erroneous stronger requirement.** Find a predicate satisfying the shifted specification but failing the requirement at all natural indices taken together. Say precisely which index witnesses the discrepancy.

**Solution.** Take V n to mean that n is nonzero. Every successor is nonzero. If the unshifted universal statement were true, specialize at zero and contradict reflexivity. An interface that silently replaced the shifted statement by an unqualified universal would force the developer to solve a new problem in degree zero.
-/

theorem zeroMatters :
    ∃ V : Nat → Prop, (∀ n, V (n+1)) ∧ ¬ ∀ n, V n := by
  exact ⟨fun n => n ≠ 0, Nat.succ_ne_zero, fun h => h 0 rfl⟩

/-!
## An induction plan that actually links

For a long argument one often has two intermediate claims in each degree. Suppose A at a degree gives B there, and B advances A by one degree. A dependency diagram suppressing degrees would show a cycle. The base case and the direction of the shift carry the real mathematical content. We can check this much of a proposed blueprint before its intermediate objects have been implemented.

**Theorem 94.3 · Two interacting families.** Suppose A holds at degree one. In every positive degree let A imply B there and B imply A at the following degree. Then B holds throughout the positive degrees.

**Proof.** Prove A at each successor by induction on its predecessor. The initial input handles degree one. To advance, use the same-degree implication and then the transition from B to A. Apply the same-degree implication once more to obtain B at each successor. Convert this family using the shift proposition.
-/

theorem linkedDegrees (A B : Nat → Prop) (start : A 1)
    (same : ∀ n, 0 < n → A n → B n)
    (advance : ∀ n, 0 < n → B n → A (n+1)) :
    PositiveDegrees B := by
  have all : ∀ n, A (n+1) := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih =>
      have pos := Nat.zero_lt_succ n
      exact advance _ pos (same _ pos ih)
  exact (shiftDegree B).mpr
    (fun n => same _ (Nat.zero_lt_succ n) (all n))

/-!
The interacting families are an exercise in planning. They make no assertion about the strategy used in the Liquid Tensor Experiment. To audit a real milestone, ask for the term that instantiates each arrow. In particular, a phrase such as by induction on the degree should turn into an identifiable base declaration and a transition whose target index can be compared with its input. A mismatch here may survive many successful local builds if each file is checked under its own provisional assumptions.

The distinction between a blueprint and the final proof is productive. A blueprint lets several people discuss a target and prepare definitions before all dependencies are ready. When the project reaches its milestone, a reader should be able to locate the precise theorem that closes each provisional obligation, including assumptions that were hidden inside structure arguments.
-/
/-!
# 95. An audit that can fail

A reviewer receives a build log and a theorem name. The build succeeded. The theorem depends on no unexpected axioms. What could still be wrong? A statement about every input might quantify only over inputs accepted by a new precondition. A computation might be checked on data produced by a faulty translation. The advertised client may rely on a stronger equality than the proof establishes. Each problem can survive a perfect check of the supplied term.

To make the issue precise, let old and fresh be predicates on the space of requests. An implementation passes a contract if it satisfies the required postcondition on every admitted request. We hold the postcondition fixed in the next experiment and vary the domain. The most dangerous example is an empty domain, but losing a single boundary case is often harder to detect.

## What would make a test decisive?
-/

def Meets {X : Type} (domain post : X → Prop) :=
  ∀ x, domain x → post x

/-!
**Theorem 95.1 · A characterization of contract transfer.** For any two request predicates old and fresh, every postcondition established on fresh transfers to old precisely when every old request is admitted by fresh.

**Proof.** Suppose the transfer rule is available. Choose fresh itself as the postcondition. It holds on fresh by identity, so transfer yields the claimed inclusion. Conversely, if old is included in fresh, feed an old request through that inclusion and apply the proof of the postcondition on fresh. The freedom to choose the postcondition gives the necessary direction.
-/

theorem transferTest {X : Type} (old fresh : X → Prop) :
    (∀ post, Meets fresh post → Meets old post) ↔
      ∀ x, old x → fresh x := by
  constructor
  · intro lift
    exact lift fresh (fun _ h => h)
  · intro inc post ok x h
    exact ok x (inc x h)

/-!
**Exercise 95.2 · A single omitted request.** Take all natural numbers as old requests. For any k remove exactly k from the new requests. Construct a postcondition passing the entire new contract and failing exactly at k. Prove both the failure and its uniqueness.

**Solution.** Use inequality with k as the postcondition. On the restricted requests it is already a premise. At k it contradicts reflexivity. At any point where it fails, decidable equality distinguishes equality with k from the alternative, and the latter alternative would supply the missing proof. Thus k is the unique witness of failure.
-/

theorem oneOmission (k : Nat) :
    ∃ post : Nat → Prop,
      Meets (fun n => n ≠ k) post ∧
      ¬ Meets (fun _ => True) post ∧
      ∀ n, ¬ post n ↔ n = k := by
  refine ⟨fun n => n ≠ k, fun _ h => h, ?_, ?_⟩
  · exact fun ok => ok k trivial rfl
  · intro n
    exact ⟨fun h => Decidable.byContradiction h, fun e ne => ne e⟩

/-!
**Proposition 95.3 · Recording both changes.** Suppose old requests are admitted by fresh and each new postcondition at an old request implies the old postcondition there. A proof of the fresh specification then implies the old specification.

**Proof.** Take an old request with its admission evidence. Translate that evidence to a fresh admission and run the supplied correctness proof. At the original request translate the resulting postcondition back, reusing the old admission evidence. Only the old domain needs a comparison of the two outputs.
-/

theorem fullTransfer {X : Type} (old fresh p q : X → Prop)
    (inc : ∀ x, old x → fresh x)
    (out : ∀ x, old x → q x → p x)
    (accepted : Meets fresh q) : Meets old p := by
  exact fun x h => out x h (accepted x (inc x h))

/-!
## A review of this book

Apply the same discipline to the dependency experiment. The postcondition promised for the trace is that it reports named references found directly in selected expressions during an instrumented build. If the reviewer silently changes the request to all files read during elaboration, the proof and the measurement both cease to address the request. The failed transfer has a concrete witness in the distinction between a theorem's final proof term and unsuccessful search attempts.

For a second example inspect the classifier of Chapter 89. Its input consists of homology classes. The function alleged to be impossible has to agree with the first bit on every representative. If a programmer quietly chooses a canonical representative before imposing that equation, a constant answer could pass the revised test. The original negative result still stands. Look for a changed binder before seeking a flaw in the quotient proof.

A release review can proceed in three passes. First write out one important signature without abbreviations, naming the operations chosen by instance search. Identify one admissible input, a borderline input and one input that should be excluded. Second trace a proof through its imported results. Read the axiom report for the top declaration and inspect the public definitions on which the statement depends. Third build the actual revision from the recorded versions and run the client that motivated the change. Keep the observed output together with the source identifier.

The exercise that started this book was deciding what one can keep after a change. The answer depends on a choice the development team must make explicit. Identify which observation the clients are entitled to preserve. Establish a local rule for it, find the places where evidence has changed and check the boundary. When a client fails, it is often the most informative description available of a previously unstated promise.

# 96. Reading guide and subject index

This guide uses chapter numbers so that it works in a reflowable edition. The companion proof index gives PDF pages for individual declarations. A citation in the guide identifies a source to read alongside the corresponding project. The examples and comparison theorems in this course are separate exercises.

## Proof assistants and libraries

**Foundations and programming.** Jeremy Avigad, Leonardo de Moura, Soonho Kong and Sebastian Ullrich, [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/). Review the chapters on induction and recursion before the history proofs. Return to structures and type classes before the examples of competing operations. When reading a proof by induction, write out the target type of the induction hypothesis before checking the tactics.

**Language reference.** [The Lean Language Reference](https://lean-lang.org/doc/reference/latest/) is useful for checking the scope of sections, generation of declarations and how the simplifier uses its arguments. The online reference can advance beyond the toolchain used here. For an experiment, keep the toolchain fixed and compare behavior only after saving the first result.

**Checking and trust.** The reference chapter [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) explains the dependency information printed by the axiom command and the significance of additional trust assumptions. In Chapter 18 compare the list of direct constants in a term with the recursive report of its axioms. Two proofs may agree on the latter while using different intermediate theorems.

**A common mathematical vocabulary.** The mathlib Community, [The Lean mathematical library](https://arxiv.org/abs/1910.09336), 2019. Read its discussion of structure hierarchies in conjunction with Chapters 19 and 68. A useful question for a design meeting is which two independently developed results should be composable without a conversion.

**Library maintenance.** Floris van Doorn, Gabriel Ebner and Robert Y. Lewis, [Maintaining a Library of Formal Mathematics](https://arxiv.org/abs/2004.03673), 2020. Read this report on tooling and documentation alongside Chapter 95. For each proposed check distinguish what the tool can find mechanically from the mathematical judgment required to settle a warning.

## Projects to study

**A definition.** Buzzard, Commelin and Massot, 2019, together with the project description linked in Chapter 93. Separate the requirements on an ambient space from the witnesses introduced at an individual point. Then read the authors' account of localization and return to the distinction between a presentation on paper and the objects that a library actually supplies.

**A proof.** The Mathlib community report linked in Chapter 94, 2022. Begin at the final theorem and mark the positive degree, parameter inequalities and the type of each argument. Follow the blueprint link in that report to see how to search backward from a goal through a large project. In your own notes distinguish a dependency of the statement from a dependency of its proof.

## Seminar projects

The following investigations have open-ended evaluation criteria. They are proposals for experiments, with no asserted outcome. The numbered exercises earlier in the book have definite answers and worked solutions.

**Project A · Granularity.** How much does grouping lose on this manuscript? Use the table of direct references from Chapter 18 as the fine graph and the chapter numbers in the proof index as the partition. For each single edit compare the projected fine report with the file report. Record the first pair of edges in any explanation that switches witnesses within a file. Try a second partition based on public operations. Report the two distributions of unnecessary work and identify at least one edge omitted by the measurement protocol.

**Project B · Search and proof.** Does a smaller proof term imply a cheaper elaboration in your examples? Use the two versions of conservative in Chapter 18. Separate a cold build from repeated runs under the same conditions. Record toolchain, imports, machine load and the exact command. Explain which part of the run your measurement includes. An inconclusive result is useful if the uncertainty is large relative to the proposed saving.

**Project C · Generalizing the compressor.** Which parts of Chapters 82 through 89 survive replacement of bits by an arbitrary field? Write the differential and the defect using subtraction. Identify the equations that previously used cancellation of two equal summands. Keep the quotient computation theorem as the client boundary and propose a test of it on a field where one plus one is nonzero. Distinguish the laws needed to construct a deformation from those needed to observe its effect on cycles.

## Subject index

**A–C.** Accessibility, 15–17. Affected declaration, 1, 6. Aggregation by files, 8–9. Axiom reports, 18, 92, 95. Boundaries of a complex, 83, 87. Build order, 2–4, 90. Certificates of absence, 14. Chain maps, 84–86. Closure operators, 19–24. Coherence, 67–71. Composition order, 77–81, 85. Compression, 87–89. Confluence, 74. Contract transfer, 95.

**D–H.** Deadline, 3, 12. Definitional equality, 67–71, 91. Deformation, 86–88. Demand, 7. Dependency measurement, 18. Derivation trees, 22. Diamonds, 68, 90. Direct image, 25–27. Directed unions, 24. Edits, 1–5, 54–58. Executable scan, 11–13. Extensionality, 19, 78, 84. Finite support, 24. Homology, 82–89. Homotopy invariance, 86.

**I–P.** Idempotence, 5, 20, 55. Import cycles, 8. Induction over histories, 1, 5–7. Instance selection, 67–71. Integration, 51–66. Lake, 90–92. Linking, 63–64, 94. Local contract, 2, 15–17. Local models, 93. Merging theories, 30–34. Normal forms, 36–40. Observations, 16, 65, 89. Overlap, 59, 74. Patches, 54–59. Proof replay, 43–47. Provenance, 6.

**Q–Z.** Quotients, 29, 33–34, 83–85. Ranking, 2–3, 8–9, 15. Reflection, 35–38. Reification, 38. Reordering work, 59–61. Restricting a build, 7, 17. Review coverage, 65, 95. Saturation, 9. Sharing, 13, 47–48. Simplification, 72–76. Stability, 10–12. Stopping interfaces, 17. Three-way merge, 57. Transport, 28, 70. Universal interpretation, 37. Verification of scripts, 45–46. Witnesses, 6, 83–84, 93.
-/

end F24
