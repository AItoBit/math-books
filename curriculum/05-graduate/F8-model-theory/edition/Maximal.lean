/-!
# Getting the ultrafilter for free

The product proof has left us with a debt. Given all finite lists of requests, can we really decide which sets of lists are large? We shall pay the debt here. It would be enough to invoke a maximality principle. Instead we prove the precise principle we need so that even this step can be checked with Lean's basic library.

## How to keep making choices without a clock

Imagine a collection of acceptable families of sets. A family is better when it contains every set in the old one. Each time a strict improvement exists, choose one. What happens after infinitely many improvements? If the families form a chain, meaning that any two are comparable by inclusion, we can try their union. For filters the critical fact is that any two sets in the union already occur together in one member of the chain.

There is a trap. Our choice of improvement need not respect inclusion. Starting from a smaller family might lead us in a completely different direction. We shall therefore construct the stages reachable by one fixed choice function, and prove that these stages themselves form a chain. There is then a last stage, the union of them all. Its chosen improvement is also a stage. Hence it cannot be strictly larger.

We work first with arbitrary subsets of a type X. Write A ⊑ B for inclusion. In this argument a family of subsets is a predicate on subsets. Its union consists of the elements belonging to some selected subset. Fix a starting subset and an operation f that never shrinks a subset. The inductive definition permits the starting point, one step of f, and unions of nonempty collections of previous stages. No clock or numbering of stages is necessary.
-/

namespace MathBooks.ModelTheory.Maximal

universe u

variable {X : Type u}

def inc (A B : X → Prop) := ∀ x, A x → B x

local infix:50 " ⊑ " => inc

def join (C : (X → Prop) → Prop) (x : X) := ∃ A, C A ∧ A x

theorem chainInc {A B C : X → Prop} (h : A ⊑ B) (k : B ⊑ C) :
    A ⊑ C := fun x a => k x (h x a)

inductive Stage (r : X → Prop) (f : (X → Prop) → X → Prop) :
    (X → Prop) → Prop where
  | root : Stage r f r
  | next {A} : Stage r f A → Stage r f (f A)
  | limit (C : (X → Prop) → Prop) : (∃ A, C A) →
      (∀ A, C A → Stage r f A) → Stage r f (join C)

variable {r : X → Prop} {f : (X → Prop) → X → Prop}

theorem startsBelow (grow : ∀ A, A ⊑ f A) {B} (hb : Stage r f B) :
    r ⊑ B := by
  induction hb with
  | root => exact fun _ h => h
  | next _ ih => exact chainInc ih (grow _)
  | limit C ne _ ih =>
    obtain ⟨A, a⟩ := ne
    exact fun x hx => ⟨A, a, ih A a x hx⟩

/-!
## A barrier at a stage

Call a stage A safe if, for every strictly smaller stage D, its successor f D is still contained in A. Assume for a moment that A is safe. We claim that every stage B either lies inside A or contains all of f A. This stronger comparison will let us prove safety itself.

**Proof.** Induct on the construction of B. The starting point lies in A. At a successor, a stage already containing f A retains it. A proper subset of A has its successor in A by safety, while A itself has successor f A. At a union, if every member lies inside A, so does the union. Otherwise a member contains f A and passes it to the union. This proves the claim.
-/

def Safe (r : X → Prop) (f : (X → Prop) → X → Prop) (A : X → Prop) :=
  ∀ D, Stage r f D → D ⊑ A → ¬ A ⊑ D → f D ⊑ A

theorem barrier (grow : ∀ A, A ⊑ f A) {A} (ha : Stage r f A)
    (ok : Safe r f A) {B} (hb : Stage r f B) : B ⊑ A ∨ f A ⊑ B := by
  induction hb with
  | root => exact .inl (startsBelow grow ha)
  | @next D hd ih =>
    rcases ih with h | h
    · by_cases k : A ⊑ D
      · have eq : D = A :=
          funext fun x => propext ⟨h x, k x⟩
        rw [eq]
        exact .inr (fun _ a => a)
      · exact .inl (ok D hd h k)
    · exact .inr (chainInc h (grow _))
  | limit C _ _ ih =>
    by_cases k : ∃ D, C D ∧ f A ⊑ D
    · obtain ⟨D, d, h⟩ := k
      exact .inr (fun x hx => ⟨D, d, h x hx⟩)
    · left
      rintro x ⟨D, d, hx⟩
      exact ((ih D d).resolve_right (fun e => k ⟨D, d, e⟩)) x hx

/-!
**Safety theorem.** Every stage is safe.

**Proof.** No stage lies strictly below the starting point. Now suppose A is safe and D is strictly below f A. By the barrier at A, the stage D lies inside A. If it is A, its successor is f A. Otherwise safety puts its successor inside A and therefore inside f A.

Finally let D be strictly below a union of safe stages. Some member B of the union must fail to lie in D. Were all of them contained in D, so would be the union. The barrier at B puts D inside B, since the alternative would put even f B inside D. Thus D is strictly smaller than B. Its successor lies in B by safety, as required. We have proved safety without ever assuming that f preserves inclusion.
-/

theorem safety (grow : ∀ A, A ⊑ f A) {A} (ha : Stage r f A) :
    Safe r f A := by
  induction ha with
  | root =>
    intro D hd _ bad
    exact False.elim (bad (startsBelow grow hd))
  | @next B hb ih =>
    intro D hd _ bad
    have db := (barrier grow hb ih hd).resolve_right bad
    by_cases bd : B ⊑ D
    · have eq : D = B := funext fun x => propext ⟨db x, bd x⟩
      rw [eq]
      exact fun _ h => h
    · exact chainInc (ih D hd db bd) (grow B)
  | limit C _ prev ih =>
    intro D hd _ bad
    have member : ∃ B, C B ∧ ¬ B ⊑ D := by
      apply Classical.byContradiction
      intro none
      apply bad
      rintro x ⟨B, b, hx⟩
      exact Classical.byContradiction fun h =>
        none ⟨B, b, fun bd => h (bd x hx)⟩
    obtain ⟨B, b, bd⟩ := member
    have db := (barrier grow (prev B b) (ih B b) hd).resolve_right
      (fun e => bd (chainInc (grow B) e))
    exact fun x hx => ⟨B, b, ih B b D hd db bd x hx⟩

theorem comparable (grow : ∀ A, A ⊑ f A) {A B} (ha : Stage r f A)
    (hb : Stage r f B) : A ⊑ B ∨ B ⊑ A := by
  rcases barrier grow ha (safety grow ha) hb with h | h
  · exact .inr h
  · exact .inl (chainInc (grow A) h)

/-!
## A maximal family

Suppose the acceptable subsets include the starting point and are closed under unions of nonempty chains. For each subset A select a superset B. When A is acceptable, require B to be acceptable too and insist on strict growth whenever possible. If no strict improvement exists choose A. For an unacceptable A there is no requirement beyond inclusion.

Every stage is acceptable by induction, since the comparison theorem justifies taking unions. The union M of all stages is a stage, and the improvement of M is a stage too. Hence that improvement lies in M. Our choice rule implies that every acceptable superset of M lies in M. This is maximality. It does not assert that M contains every other acceptable subset.
-/

def Closed (good : (X → Prop) → Prop) :=
  ∀ C : (X → Prop) → Prop, (∃ A, C A) → (∀ A, C A → good A) →
    (∀ A B, C A → C B → A ⊑ B ∨ B ⊑ A) → good (join C)

theorem maximal (good : (X → Prop) → Prop) (hr : good r)
    (closed : Closed good) :
    ∃ M, r ⊑ M ∧ good M ∧ ∀ B, good B → M ⊑ B → B ⊑ M := by
  have improve (A : X → Prop) : ∃ B, A ⊑ B ∧
      (good A → good B) ∧ (B ⊑ A → ∀ D, good D → A ⊑ D → D ⊑ A) := by
    by_cases h : ∃ D, good D ∧ A ⊑ D ∧ ¬ D ⊑ A
    · obtain ⟨D, ok, ad, da⟩ := h
      exact ⟨D, ad, fun _ => ok, fun e => False.elim (da e)⟩
    · exact ⟨A, fun _ a => a, fun a => a, fun _ D d ad =>
        Classical.byContradiction fun da => h ⟨D, d, ad, da⟩⟩
  let step := fun A => Classical.choose (improve A)
  have grow : ∀ A, A ⊑ step A := fun A => (Classical.choose_spec (improve A)).1
  have valid {A} (ha : Stage r step A) : good A := by
    induction ha with
    | root => exact hr
    | @next B _ ih => exact (Classical.choose_spec (improve B)).2.1 ih
    | limit C ne prev ih =>
      exact closed C ne ih (fun A B a b => comparable grow (prev A a) (prev B b))
  let M := join (Stage r step)
  have hm : Stage r step M :=
    Stage.limit _ ⟨r, Stage.root⟩ (fun _ h => h)
  have back : step M ⊑ M := fun x hx => ⟨step M, Stage.next hm, hx⟩
  exact ⟨M, startsBelow grow hm, valid hm,
    (Classical.choose_spec (improve M)).2.2 back⟩

end MathBooks.ModelTheory.Maximal

/-!
## From maximality to a decision

A proper filter contains the whole index set, is upward closed, is closed under intersections, and excludes the empty set. It meets the union requirement. Indeed, a nonempty chain supplies a member containing the whole set. No member contains the empty set. Upward closure is inherited from the member containing the given set. Finally, two proposed members of the union occur together in the larger of the two filters that supplied them. That filter contains their intersection.

Suppose we want to add a set P to a filter F. The smallest possible extension consists of all sets containing S ∩ P for some S already in F. It contains P by taking S to be the whole set, and contains any old member S by using S itself. To intersect two such sets use the intersection of their two old witnesses. There is exactly one danger. If the empty set enters, some old S is disjoint from P. Then the complement of P was already in F. Conversely that complement would force the empty intersection.

It follows that a maximal proper filter decides P. Either its complement belongs to the filter, or we can adjoin P and maximality says it was there already. Both cannot belong to a proper filter.
-/

namespace MathBooks.ModelTheory.Products

open MathBooks.ModelTheory.Maximal

local infix:50 " ⊑ " => inc

variable {I : Type}

structure Proper (F : (I → Prop) → Prop) : Prop where
  full : F (fun _ => True)
  up : ∀ {P Q}, (∀ i, P i → Q i) → F P → F Q
  meet : ∀ {P Q}, F P → F Q → F (fun i => P i ∧ Q i)
  empty : ¬ F (fun _ => False)

theorem chainUnion : Closed (@Proper I) := by
  intro C ne good linear
  obtain ⟨D, d⟩ := ne
  constructor
  · exact ⟨D, d, (good D d).full⟩
  · rintro P Q le ⟨A, a, hp⟩
    exact ⟨A, a, (good A a).up le hp⟩
  · rintro P Q ⟨A, a, hp⟩ ⟨B, b, hq⟩
    rcases linear A B a b with ab | ba
    · exact ⟨B, b, (good B b).meet (ab P hp) hq⟩
    · exact ⟨A, a, (good A a).meet hp (ba Q hq)⟩
  · rintro ⟨A, a, bad⟩
    exact (good A a).empty bad

def adjoin (F : (I → Prop) → Prop) (P Q : I → Prop) :=
  ∃ S, F S ∧ ∀ i, S i → P i → Q i

theorem stillProper {F : (I → Prop) → Prop} (h : Proper F)
    {P : I → Prop} (free : ¬ F (fun i => ¬ P i)) : Proper (adjoin F P) := by
  constructor
  · exact ⟨_, h.full, fun _ _ _ => True.intro⟩
  · rintro A B le ⟨S, hs, a⟩
    exact ⟨S, hs, fun i s p => le i (a i s p)⟩
  · rintro A B ⟨S, hs, a⟩ ⟨T, ht, b⟩
    exact ⟨_, h.meet hs ht, fun i e p => ⟨a i e.1 p, b i e.2 p⟩⟩
  · rintro ⟨S, hs, empty⟩
    exact free (h.up (fun i s p => empty i s p) hs)

theorem decideSets {F : (I → Prop) → Prop} (h : Proper F) :
    ∃ V : Vote I, F ⊑ V.large := by
  obtain ⟨M, fm, m, last⟩ := maximal Proper h chainUnion
  have rule (P : I → Prop) : M (fun i => ¬ P i) ↔ ¬ M P := by
    constructor
    · intro n p
      exact m.empty (m.up (fun _ e => e.1 e.2) (m.meet n p))
    · intro np
      apply Classical.byContradiction
      intro free
      have larger : M ⊑ adjoin M P :=
        fun S s => ⟨S, s, fun _ x _ => x⟩
      exact np (last _ (stillProper m free) larger P
        ⟨_, m.full, fun _ _ p => p⟩)
  exact ⟨⟨M, m.full, m.up, m.meet, rule⟩, fm⟩

/-!
## All finite requests at once

Return to the finite lists. Say that a list b covers a when it contains every entry of a. The cone of a consists of its covers. Call a set large for now if it contains a cone. The whole space contains the cone of the empty list. A cone always contains its defining list, so the empty set cannot be large. Supersets plainly work. The cone of the concatenation of two lists sits in both original cones, which proves the intersection rule. We have obtained a proper filter.

By the previous theorem there is an ultrafilter extending this filter. It contains the cone of each singleton list. Thus it is fine. No decision can invalidate any of our original requests.

**Compactness for graph formulas.** If every finite list of formulas from an indexed family is simultaneously satisfiable, the entire family is simultaneously satisfiable.

**Proof.** Choose a model with an assignment for each list. Construct the fine ultrafilter just proved to exist and apply the product construction from the preceding chapter. The same assignment in the product works for every request. For the converse, restrict this common solution to any list. The proof uses small graphs and an index type in the same universe. It allows repetitions in a list and free variables shared between formulas.
-/

variable {J : Type}

def covers (b a : List J) := ∀ j ∈ a, j ∈ b

def coneFilter (P : List J → Prop) :=
  ∃ a, ∀ b, covers b a → P b

theorem properCones : Proper (@coneFilter J) := by
  constructor
  · exact ⟨[], fun _ _ => True.intro⟩
  · rintro A B le ⟨a, h⟩
    exact ⟨a, fun b e => le b (h b e)⟩
  · rintro A B ⟨a, h⟩ ⟨b, k⟩
    refine ⟨a ++ b, fun c e => ⟨h c ?_, k c ?_⟩⟩
    · exact fun j hj => e j (List.mem_append.mpr (.inl hj))
    · exact fun j hj => e j (List.mem_append.mpr (.inr hj))
  · rintro ⟨a, h⟩
    exact h a (fun _ e => e)

theorem fineVote : ∃ V : Vote (List J), ∀ j, V.large (fun l => j ∈ l) := by
  obtain ⟨V, contain⟩ := decideSets (properCones (J := J))
  exact ⟨V, fun j => contain _ ⟨[j], fun b e => e j (by simp)⟩⟩

theorem graphCompactness (p : J → FirstOrder) :
    (∃ G : Digraph.{0}, ∃ a : Nat → G.Carrier, ∀ j, (p j).eval G a) ↔
    ∀ l : List J, ∃ H : Digraph.{0}, ∃ s : Nat → H.Carrier,
      ∀ j ∈ l, (p j).eval H s := by
  constructor
  · rintro ⟨G, a, h⟩ l
    exact ⟨G, a, fun j _ => h j⟩
  · intro fin
    obtain ⟨V, fine⟩ := fineVote (J := J)
    let G := fun l => Classical.choose (fin l)
    have ok (l : List J) : ∃ s : Nat → (G l).Carrier,
        ∀ j ∈ l, (p j).eval (G l) s := Classical.choose_spec (fin l)
    exact assemble p V fine G (fun l => Classical.choose (ok l))
      (fun l => Classical.choose_spec (ok l))

/-!
**Exercise.** Where would the proof fail if we allowed each formula on a finite list to use its own assignment?

**Hint.** Use two variables and only equality.

**Solution.** The requirements that the two variables agree and that they differ can each be met in the same two-vertex graph. They cannot share an assignment. In the proof there would be no common row for a variable at a list containing both requests. For sentences this particular difficulty disappears because their truth is independent of the assignment.
-/

end MathBooks.ModelTheory.Products
