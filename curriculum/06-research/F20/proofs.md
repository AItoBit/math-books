# F20 · Proof index

All 46 named theorem and lemma bodies below occur in full in both reading editions, in Lean source order. Select a name for the code or the page number for the printed proof. The last column gives the file in the EPUB spine.

Signatures use the local notation and variables of the linked section. The [Lean audit](axioms.txt) records the dependencies of each declaration. Text identity checks do not establish that all informal arguments have been formalized.

| Lean 4 declaration and local hypotheses | PDF | EPUB |
| --- | ---: | --- |
| [F20.shorten](F20.lean#L50)<br><code>theorem shorten {m n : Nat} {x y : Stream} (a : Agree n x y) (h : m ≤ n) : Agree m x y</code> | [5](F20.pdf#page=5) | `r1.xhtml` |
| [F20.turn](F20.lean#L54)<br><code>theorem turn {n : Nat} {x y : Stream} (a : Agree n x y) : Agree n y x</code> | [5](F20.pdf#page=5) | `r1.xhtml` |
| [F20.lamp_local](F20.lean#L80)<br><code>theorem lamp_local : Local lamp</code> | [5](F20.pdf#page=5) | `r1.xhtml` |
| [F20.lamp_deadlines](F20.lean#L86)<br><code>theorem lamp_deadlines (N : Nat) : Bounds lamp N ↔ 3 ≤ N</code> | [6](F20.pdf#page=6) | `r1.xhtml` |
| [F20.no_simultaneous_flash](F20.lean#L104)<br><code>theorem no_simultaneous_flash : ¬ ∃ n, ∀ x, lamp n x</code> | [6](F20.pdf#page=6) | `r1.xhtml` |
| [F20.hit_transfer](F20.lean#L146)<br><code>theorem hit_transfer {B : Test} (loc : Local B) {n : Nat} {x y : Stream} (a : Agree n x y) : Hit B n x → Hit B n y</code> | [7](F20.pdf#page=7) | `r2.xhtml` |
| [F20.avoidance_tree](F20.lean#L152)<br><code>theorem avoidance_tree {B : Test} (loc : Local B) : Tree (Avoid B)</code> | [8](F20.pdf#page=8) | `r2.xhtml` |
| [F20.uniform_of_wkl](F20.lean#L169)<br><code>theorem uniform_of_wkl (w : WKL) : UniformBars := by intro B loc bar apply Classical.byContradiction intro fail have levels : EveryLevel (Avoid B)</code> | [8](F20.pdf#page=8) | `r2.xhtml` |
| [F20.wkl_of_uniform](F20.lean#L193)<br><code>theorem wkl_of_uniform (u : UniformBars) : WKL := by intro T tree levels apply Classical.byContradiction intro none let B : Test := fun n x =&gt; ¬ T n x have loc : Local B := fun n x y a =&gt; not_congr (tree.respects n x y a) have bar : Bar B</code> | [9](F20.pdf#page=9) | `r2.xhtml` |
| [F20.path_deadline_equivalence](F20.lean#L208)<br><code>theorem path_deadline_equivalence : WKL ↔ UniformBars</code> | [9](F20.pdf#page=9) | `r2.xhtml` |
| [F20.foresight_bar](F20.lean#L229)<br><code>theorem foresight_bar : Bar foresight</code> | [10](F20.pdf#page=10) | `r3.xhtml` |
| [F20.spike_escapes](F20.lean#L239)<br><code>theorem spike_escapes (N : Nat) : ¬ Hit foresight N (spike (N + 1))</code> | [10](F20.pdf#page=10) | `r3.xhtml` |
| [F20.foresight_unbounded](F20.lean#L246)<br><code>theorem foresight_unbounded : ¬ ∃ N, Bounds foresight N</code> | [10](F20.pdf#page=10) | `r3.xhtml` |
| [F20.foresight_nonlocal](F20.lean#L250)<br><code>theorem foresight_nonlocal : ¬ Local foresight</code> | [10](F20.pdf#page=10) | `r3.xhtml` |
| [F20.ready_transfer](F20.lean#L275)<br><code>theorem ready_transfer {P : Test} {d : Nat → Nat} (h : Scheduled P d) {n : Nat} {x y : Stream} (a : Agree n x y) : Ready P d n x → Ready P d n y</code> | [11](F20.pdf#page=11) | `r3.xhtml` |
| [F20.ready_local](F20.lean#L281)<br><code>theorem ready_local {P : Test} {d : Nat → Nat} (h : Scheduled P d) : Local (Ready P d)</code> | [11](F20.pdf#page=11) | `r3.xhtml` |
| [F20.ready_bar](F20.lean#L285)<br><code>theorem ready_bar {P : Test} (d : Nat → Nat) (h : Bar P) : Bar (Ready P d)</code> | [12](F20.pdf#page=12) | `r3.xhtml` |
| [F20.cover_equivalence](F20.lean#L304)<br><code>theorem cover_equivalence : WKL ↔ FiniteSubcover</code> | [12](F20.pdf#page=12) | `r3.xhtml` |
| [F20.viable_root](F20.lean#L337)<br><code>theorem viable_root {T : Test} (levels : EveryLevel T) (x : Stream) : Viable T 0 x</code> | [13](F20.pdf#page=13) | `r4.xhtml` |
| [F20.viable_member](F20.lean#L343)<br><code>theorem viable_member {T : Test} {n : Nat} {x : Stream} (tree : Tree T) (v : Viable T n x) : T n x</code> | [13](F20.pdf#page=13) | `r4.xhtml` |
| [F20.put_agrees](F20.lean#L361)<br><code>theorem put_agrees (x : Stream) (n : Nat) (b : Bool) : Agree n x (put x n b)</code> | [14](F20.pdf#page=14) | `r4.xhtml` |
| [F20.put_extends](F20.lean#L366)<br><code>theorem put_extends {x y : Stream} {n : Nat} {b : Bool} (a : Agree n x y) (e : y n = b) : Agree (n + 1) (put x n b) y</code> | [14](F20.pdf#page=14) | `r4.xhtml` |
| [F20.right_viable](F20.lean#L381)<br><code>theorem right_viable {T : Test} {n : Nat} {x : Stream} (tree : Tree T) (v : Viable T n x) (dead : ¬ Viable T (n + 1) (put x n false)) : Viable T (n + 1) (put x n true) := by unfold Viable at dead obtain ⟨k, hk⟩ := Classical.not_forall.mp dead intro m obtain ⟨y, a, hy⟩ := v (max m k) have right : y n = true</code> | [15](F20.pdf#page=15) | `r4.xhtml` |
| [F20.stage_viable](F20.lean#L417)<br><code>theorem stage_viable {T : Test} (tree : Tree T) (levels : EveryLevel T) (n : Nat) : Viable T n (stage T n)</code> | [16](F20.pdf#page=16) | `r4.xhtml` |
| [F20.stage_step](F20.lean#L428)<br><code>theorem stage_step (T : Test) (n : Nat) : Agree n (stage T n) (stage T (n + 1))</code> | [16](F20.pdf#page=16) | `r4.xhtml` |
| [F20.stage_agrees](F20.lean#L440)<br><code>theorem stage_agrees (T : Test) {m n : Nat} (le : m ≤ n) : Agree m (stage T m) (stage T n)</code> | [16](F20.pdf#page=16) | `r4.xhtml` |
| [F20.branch_prefix](F20.lean#L459)<br><code>theorem branch_prefix (T : Test) (n : Nat) : Agree n (branch T) (stage T n)</code> | [17](F20.pdf#page=17) | `r4.xhtml` |
| [F20.branch_path](F20.lean#L464)<br><code>theorem branch_path {T : Test} (tree : Tree T) (levels : EveryLevel T) : Path T (branch T)</code> | [17](F20.pdf#page=17) | `r4.xhtml` |
| [F20.classical_wkl](F20.lean#L470)<br><code>theorem classical_wkl : WKL</code> | [17](F20.pdf#page=17) | `r4.xhtml` |
| [F20.classical_uniform](F20.lean#L473)<br><code>theorem classical_uniform : UniformBars</code> | [17](F20.pdf#page=17) | `r4.xhtml` |
| [F20.classical_finite_cover](F20.lean#L476)<br><code>theorem classical_finite_cover : FiniteSubcover</code> | [17](F20.pdf#page=17) | `r4.xhtml` |
| [F20.settles_later](F20.lean#L499)<br><code>theorem settles_later {f : Stream → Nat} {m n : Nat} {x : Stream} (h : Settled f m x) (le : m ≤ n) : Settled f n x</code> | [18](F20.pdf#page=18) | `r5.xhtml` |
| [F20.settles_nearby](F20.lean#L503)<br><code>theorem settles_nearby {f : Stream → Nat} {n : Nat} {x y : Stream} (h : Settled f n x) (a : Agree n x y) : Settled f n y</code> | [18](F20.pdf#page=18) | `r5.xhtml` |
| [F20.display_transfer](F20.lean#L524)<br><code>theorem display_transfer {f : Stream → Nat} {n : Nat} {x y : Stream} (a : Agree n x y) (h : Display f n x) : Display f n y</code> | [19](F20.pdf#page=19) | `r5.xhtml` |
| [F20.common_bound](F20.lean#L530)<br><code>theorem common_bound (w : WKL) {f : Stream → Nat} (c : Continuous f) : ∃ N, ∀ x, Settled f N x ∧ f x ≤ N := by have loc : Local (Display f) := fun _ _ _ a =&gt; ⟨display_transfer a, display_transfer (turn a)⟩ have bar : Bar (Display f)</code> | [19](F20.pdf#page=19) | `r5.xhtml` |
| [F20.least_witness](F20.lean#L555)<br><code>theorem least_witness (P : Nat → Prop) (ex : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m</code> | [20](F20.pdf#page=20) | `r5.xhtml` |
| [F20.first_spec](F20.lean#L570)<br><code>theorem first_spec {B : Test} (bar : Bar B) (x : Stream) : B (firstFlash bar x) x ∧ ∀ i, B i x → firstFlash bar x ≤ i</code> | [20](F20.pdf#page=20) | `r5.xhtml` |
| [F20.first_settled](F20.lean#L580)<br><code>theorem first_settled {B : Test} (loc : Local B) (bar : Bar B) (x : Stream) : Settled (firstFlash bar) (firstFlash bar x) x</code> | [20](F20.pdf#page=20) | `r5.xhtml` |
| [F20.bounded_equivalence](F20.lean#L599)<br><code>theorem bounded_equivalence : WKL ↔ BoundedOutputs</code> | [21](F20.pdf#page=21) | `r5.xhtml` |
| [F20.torn_local](F20.lean#L626)<br><code>theorem torn_local : Local torn</code> | [22](F20.pdf#page=22) | `r6.xhtml` |
| [F20.torn_levels](F20.lean#L632)<br><code>theorem torn_levels : EveryLevel torn</code> | [22](F20.pdf#page=22) | `r6.xhtml` |
| [F20.torn_no_path](F20.lean#L635)<br><code>theorem torn_no_path : ¬ ∃ x, Path torn x</code> | [22](F20.pdf#page=22) | `r6.xhtml` |
| [F20.torn_not_tree](F20.lean#L642)<br><code>theorem torn_not_tree : ¬ Tree torn</code> | [22](F20.pdf#page=22) | `r6.xhtml` |
| [F20.core_tree](F20.lean#L660)<br><code>theorem core_tree {P : Test} (loc : Local P) : Tree (Core P)</code> | [23](F20.pdf#page=23) | `r6.xhtml` |
| [F20.core_path](F20.lean#L669)<br><code>theorem core_path (P : Test) (x : Stream) : Path (Core P) x ↔ Path P x</code> | [23](F20.pdf#page=23) | `r6.xhtml` |
| [F20.consistency_equivalence](F20.lean#L684)<br><code>theorem consistency_equivalence : WKL ↔ ConsistencyPrinciple</code> | [23](F20.pdf#page=23) | `r6.xhtml` |
