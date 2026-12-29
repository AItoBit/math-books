import Std

set_option warningAsError true

namespace C26.Query

/-!
# Reading a row at a time

Fix the internal choices of a solver. The first request has a fixed row
number, but the next request may depend on the answer. Record three possible
continuations at each request. A zero answer says that the row was ordinary.
The other answers identify the hidden row and report its sign.

A leaf stores the decoded sign of the estimate. Giving a solver a success
whenever this sign is right can only help on a task whose loss guarantee
implies correct sign recovery. A false bit means negative and a true bit
means positive. Arbitrary finite trees allow early stopping, repeated calls
and calls even after the sign has been observed.

The candidate list is supplied separately. Its entries are distinct row
labels. Any request outside that list receives the ordinary reply. This
allows auxiliary rows with known, fixed data to be treated as ordinary
observations. Their known contribution can be built into the solver.
-/

inductive Tree where
  | stop (sign : Bool)
  | ask (row : Nat) (zero neg pos : Tree)

def run (t : Tree) (j : Nat) (s : Bool) : Bool :=
  match t with
  | .stop a => a
  | .ask i z n p =>
    if i = j then (if s then run p j s else run n j s)
    else run z j s

def history (t : Tree) (j : Nat) (s : Bool) : List Nat :=
  match t with
  | .stop _ => []
  | .ask i z n p =>
    i :: (if i = j then
      (if s then history p j s else history n j s)
      else history z j s)

def path : Tree → List Nat
  | .stop _ => []
  | .ask i z _ _ => i :: path z

def guess : Tree → Bool
  | .stop a => a
  | .ask _ z _ _ => guess z

/-!
## A transcript argument

A hit is exactly membership on the all-zero path. At a request for the
hidden row, both lists already contain that row as their head. At any
other request the zero branch is the actual continuation, so the problem
reduces to the shorter tree. On a miss this argument preserves the whole
list of requested indices as well as the final bit.
-/

theorem hit_iff (t : Tree) (j : Nat) (s : Bool) :
    j ∈ history t j s ↔ j ∈ path t := by
  induction t with
  | stop => simp [history, path]
  | ask i z n p ih _ _ =>
    by_cases h : i = j
    · simp [history, path, h]
    · simp [history, path, h, ih]

theorem miss (t : Tree) (j : Nat) (s : Bool)
    (h : j ∉ path t) :
    history t j s = path t ∧ run t j s = guess t := by
  induction t with
  | stop => exact ⟨rfl, rfl⟩
  | ask i z n p ih _ _ =>
    simp only [path, List.mem_cons, not_or] at h
    obtain ⟨a,b⟩ := ih h.2
    simp [history, path, run, guess, Ne.symm h.1, a, b]

/-!
## Distinct requests on promised inputs

Filter the candidate list by membership in a record of calls. Thus
requesting the same row twice never earns two credits. A distinct candidate
filter is a subset of the record, so its length is also bounded by the
number of calls, repetitions included.
-/

def count (xs log : List Nat) : Nat :=
  (xs.filter (fun j => decide (j ∈ log))).length

def hitCount (xs : List Nat) (t : Tree) : Nat :=
  count xs (path t)

theorem count_le_length (xs log : List Nat) (hx : xs.Nodup) :
    count xs log ≤ log.length := by
  unfold count
  apply List.Nodup.length_le_of_subset
  · exact hx.sublist List.filter_sublist
  · intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2

theorem hitCount_le_length (xs : List Nat) (t : Tree)
    (hx : xs.Nodup) : hitCount xs t ≤ (path t).length :=
  count_le_length xs (path t) hx

/-!
One subtlety is that an entirely zero input is outside the promise.
A solver that eventually reads all rows might behave extravagantly
afterwards on this fictitious input. Here is a way around that issue.
There exists a real hidden position at which the solver visits every
candidate on the zero path, possibly among additional calls.

At the first query i, postpone a hit if any candidate different from i
is still available. Apply the same reasoning to the zero continuation
on just these other candidates. The initial query itself covers i.
If no different candidate is available then querying i covers the whole
list immediately. At an early stop there is nothing to cover.
-/

theorem last_candidate (t : Tree) (xs : List Nat) (h : xs ≠ []) :
    ∃ j ∈ xs, ∀ s, ∀ k ∈ xs, k ∈ path t → k ∈ history t j s := by
  induction t generalizing xs with
  | stop =>
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil xs h
    exact ⟨j,hj,by simp [path]⟩
  | ask i z n p ih _ _ =>
    let ys := xs.filter (fun k => decide (k ≠ i))
    have mem (k : Nat) : k ∈ ys ↔ k ∈ xs ∧ k ≠ i := by
      simp [ys]
    by_cases e : ys = []
    · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil xs h
      refine ⟨j,hj,?_⟩
      intro s k hk _
      have eq : k = i := by
        apply Classical.byContradiction
        intro ne
        have a := (mem k).mpr ⟨hk,ne⟩
        simp [e] at a
      simp [history, eq]
    · obtain ⟨j,hj,cover⟩ := ih ys e
      obtain ⟨hjs,hji⟩ := (mem j).mp hj
      refine ⟨j,hjs,?_⟩
      intro s k hk ht
      simp only [path, List.mem_cons] at ht
      simp only [history, ite_eq_right (Ne.symm hji), List.mem_cons]
      by_cases eq : k = i
      · exact Or.inl eq
      · exact Or.inr (cover s k ((mem k).mpr ⟨hk,eq⟩)
          (ht.resolve_left eq))

def Within (xs : List Nat) (t : Tree) (m : Nat) : Prop :=
  ∀ j ∈ xs, ∀ s, count xs (history t j s) ≤ m

theorem path_bound (xs : List Nat) (t : Tree) (m : Nat)
    (hx : xs.Nodup) (h : Within xs t m) :
    hitCount xs t ≤ m := by
  by_cases empty : xs = []
  · simp [empty,hitCount,count]
  obtain ⟨j,hj,cov⟩ := last_candidate t xs empty
  apply Nat.le_trans _ (h j hj false)
  unfold hitCount count
  apply List.Nodup.length_le_of_subset (hx.sublist List.filter_sublist)
  intro k hk
  obtain ⟨a,b⟩ := List.mem_filter.mp hk
  exact List.mem_filter.mpr
    ⟨a, decide_eq_true (cov false k a (of_decide_eq_true b))⟩

/-!
## Counting successes without a distributional assumption on the solver

For a missed row the two executions end at the same sign. Exactly one
of them is correct. Even if a hit were always used optimally, it could
add only one more success. Induction on the list of possible positions
turns these local statements into the global count. This is the part
of the argument which would be lost by assuming a bound on the total
number of successes at the start.
-/

def win (t : Tree) (j : Nat) (s : Bool) : Nat :=
  if run t j s = s then 1 else 0

def wins (xs : List Nat) (t : Tree) : Nat :=
  (xs.map (fun j => win t j false + win t j true)).sum

theorem win_le_one (t : Tree) (j : Nat) (s : Bool) :
    win t j s ≤ 1 := by
  unfold win
  split <;> omega

theorem one_on_miss (t : Tree) (j : Nat) (h : j ∉ path t) :
    win t j false + win t j true = 1 := by
  unfold win
  rw [(miss t j false h).2, (miss t j true h).2]
  cases guess t <;> decide

theorem wins_bound (xs : List Nat) (t : Tree) :
    wins xs t ≤ xs.length + hitCount xs t := by
  unfold wins hitCount count
  induction xs with
  | nil => exact Nat.le_refl _
  | cons j xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,
      List.filter_cons,decide_eq_true_eq]
    split
    · simp only [List.length_cons]
      have := win_le_one t j false
      have := win_le_one t j true
      omega
    · next h =>
      have := one_on_miss t j h
      omega

/-!
Proposition 1.2 compares the success count with nine tenths of twice
the number of candidates. The denominators have been cleared. For a
duplicate-free candidate list the right-hand side counts distinct rows.
-/

theorem necessary (xs : List Nat) (t : Tree)
    (h : 18 * xs.length ≤ 10 * wins xs t) :
    4 * xs.length ≤ 5 * hitCount xs t := by
  have := wins_bound xs t
  omega

/-!
## A population of seeds

A list of trees describes a uniform finite random tape. Different tapes
can select identical trees. Repetitions are retained in the sum, which
lets us encode rational mixtures by a common denominator. The tape law
is the same on every input. Uniform success means that for each position
and each sign, at least nine tenths of tapes produce the right answer.
The nonempty tape hypothesis is used when cancelling its length.
-/

def successes (ts : List Tree) (j : Nat) (s : Bool) : Nat :=
  (ts.map (fun t => win t j s)).sum

def Uniform (xs : List Nat) (ts : List Tree) : Prop :=
  ∀ j ∈ xs, ∀ s, 9 * ts.length ≤ 10 * successes ts j s

def joint (xs : List Nat) (ts : List Tree) : Nat :=
  (ts.map (fun t => wins xs t)).sum

def exposure (xs : List Nat) (ts : List Tree) : Nat :=
  (ts.map (fun t => hitCount xs t)).sum

/-!
First sum by tapes. For each tape there is one potential success per
row plus at most one more per distinct candidate on its zero path.
Adding these bounds yields the uniform baseline plus the total exposure.
-/

theorem joint_bound (xs : List Nat) (ts : List Tree) :
    joint xs ts ≤ xs.length * ts.length + exposure xs ts := by
  induction ts with
  | nil => simp [joint, exposure]
  | cons t ts ih =>
    change wins xs t + joint xs ts ≤
      xs.length * (ts.length + 1) + (hitCount xs t + exposure xs ts)
    rw [Nat.mul_succ]
    have := wins_bound xs t
    omega

/-!
Now sum by positions. Inserting a new row creates two new columns of
success indicators in the tape-by-input table. The total grows by the
sum over each of those columns. The proof adds one tape at a time, so
the identity does not require an independence assumption between outcomes
on different inputs evaluated on the same tape.
-/

theorem joint_cons (j : Nat) (xs : List Nat) (ts : List Tree) :
    joint (j :: xs) ts =
      successes ts j false + successes ts j true + joint xs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (win t j false + win t j true + wins xs t) +
      joint (j :: xs) ts =
        (win t j false + successes ts j false) +
        (win t j true + successes ts j true) +
        (wins xs t + joint xs ts)
    omega

theorem joint_lower (xs : List Nat) (ts : List Tree)
    (h : Uniform xs ts) :
    18 * (xs.length * ts.length) ≤ 10 * joint xs ts := by
  induction xs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.mul_zero]
    exact Nat.zero_le _
  | cons j xs ih =>
    have a := h j (by simp) false
    have b := h j (by simp) true
    have c := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
    have grow : (j :: xs).length * ts.length =
        xs.length * ts.length + ts.length :=
      Nat.succ_mul xs.length ts.length
    rw [joint_cons, grow]
    omega

/-!
The factor four fifths applies already to mean exposure. The average
constraint is necessary even before imposing a common worst-case query
budget. Here the mean is written with its denominator cleared.
-/

theorem mean_exposure (xs : List Nat) (ts : List Tree)
    (h : Uniform xs ts) :
    4 * (xs.length * ts.length) ≤ 5 * exposure xs ts := by
  have := joint_lower xs ts h
  have := joint_bound xs ts
  omega

theorem exposure_bound (xs : List Nat) (ts : List Tree) (m : Nat)
    (hm : ∀ t ∈ ts, hitCount xs t ≤ m) :
    exposure xs ts ≤ m * ts.length := by
  induction ts with
  | nil => simp [exposure]
  | cons t ts ih =>
    have a := hm t (by simp)
    have b := ih (fun q hq => hm q (List.mem_cons_of_mem t hq))
    change hitCount xs t + exposure xs ts ≤ m * (ts.length + 1)
    rw [Nat.mul_succ]
    omega

/-!
If every tape has budget m, its exposure also has that bound. Multiply
the per-tape ceiling by the number of tapes, compare with the lower
bound and divide through by the positive tape count. The arithmetic
also works for repeated candidate labels counted with multiplicity.
The distinct-list hypothesis in the interface ensures a row budget
counts distinct positions.
-/

theorem budget (xs : List Nat) (ts : List Tree) (m : Nat)
    (_hx : xs.Nodup) (ht : ts ≠ [])
    (hm : ∀ t ∈ ts, hitCount xs t ≤ m) (h : Uniform xs ts) :
    4 * xs.length ≤ 5 * m := by
  have a := mean_exposure xs ts h
  have b := exposure_bound xs ts m hm
  have c : 0 < ts.length := by
    cases ts <;> simp_all
  apply Nat.le_of_mul_le_mul_right _ c
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem actual_budget (xs : List Nat) (ts : List Tree) (m : Nat)
    (hx : xs.Nodup) (ht : ts ≠ [])
    (hm : ∀ t ∈ ts, Within xs t m) (h : Uniform xs ts) :
    4 * xs.length ≤ 5 * m :=
  budget xs ts m hx ht
    (fun t ht' => path_bound xs t m hx (hm t ht')) h

/-!
## Exercise 1.3, the lower bound

With fifteen candidates the inequality becomes sixty at most five
times the budget. Thus even a solver that adapts its queries to all
previous replies cannot attain the stated guarantee with eleven.
The second version charges only the queries on promised inputs.
-/

theorem fifteen (ts : List Tree) (m : Nat) (ht : ts ≠ [])
    (hm : ∀ t ∈ ts, hitCount (List.range 15) t ≤ m)
    (h : Uniform (List.range 15) ts) : 12 ≤ m := by
  have a := budget _ ts m List.nodup_range ht hm h
  rw [List.length_range] at a
  omega

theorem actual_fifteen (ts : List Tree) (m : Nat) (ht : ts ≠ [])
    (hm : ∀ t ∈ ts, Within (List.range 15) t m)
    (h : Uniform (List.range 15) ts) : 12 ≤ m :=
  fifteen ts m ht
    (fun t b => path_bound _ t m List.nodup_range (hm t b)) h

end C26.Query
