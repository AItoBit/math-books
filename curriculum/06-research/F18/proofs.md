# F18 · Proof index

All 35 named theorem and lemma bodies below occur in full in both reading editions, in Lean source order. Select a name for the code or the page number for the printed proof. The last column gives the file in the EPUB spine.

Signatures use the local notation and variables of the linked section. The [Lean audit](axioms.txt) records the dependencies of each declaration. Text identity checks do not establish that all informal arguments have been formalized.

| Lean 4 declaration and local hypotheses | PDF | EPUB |
| --- | ---: | --- |
| [F18.trace_pieces](F18.lean#L74)<br><code>theorem trace_pieces {X : Type} [LE X] {S : X → Prop} (h : Pieces S) (u : Nat → X) (hu : ∀ i j, i ≤ j → u i ≤ u j) : Pieces (fun i =&gt; S (u i))</code> | [4](F18.pdf#page=4) | `r1.xhtml` |
| [F18.convex_settles](F18.lean#L106)<br><code>theorem convex_settles {P : Nat → Prop} (h : Convex P) : Settles P</code> | [5](F18.pdf#page=5) | `r1.xhtml` |
| [F18.pieces_settle](F18.lean#L137)<br><code>theorem pieces_settle {P : Nat → Prop} (h : Pieces P) : Settles P</code> | [6](F18.pdf#page=6) | `r1.xhtml` |
| [F18.sampled_tail](F18.lean#L150)<br><code>theorem sampled_tail {X : Type} [LE X] {S : X → Prop} (h : Pieces S) (u : Nat → X) (hu : ∀ i j, i ≤ j → u i ≤ u j) : Settles (fun i =&gt; S (u i))</code> | [6](F18.pdf#page=6) | `r1.xhtml` |
| [F18.alternating_obstruction](F18.lean#L175)<br><code>theorem alternating_obstruction {X : Type} [LE X] {S : X → Prop} (u : Nat → X) (hu : ∀ i j, i ≤ j → u i ≤ u j) (he : ∀ n, S (u (2 * n))) (ho : ∀ n, ¬ S (u (2 * n + 1))) : ¬ Pieces S</code> | [6](F18.pdf#page=6) | `r1.xhtml` |
| [F18.reversing_observer](F18.lean#L196)<br><code>theorem reversing_observer : Convex (fun x : Nat =&gt; x = 0) ∧ ¬ Settles (fun n =&gt; n % 2 = 0)</code> | [7](F18.pdf#page=7) | `r1.xhtml` |
| [F18.reduced_unique](F18.lean#L259)<br><code>theorem reduced_unique {x y : Pair} (hx : Reduced x) (hy : Reduced y) (he : Same x y) : x = y</code> | [8](F18.pdf#page=8) | `r2.xhtml` |
| [F18.power_reduced](F18.lean#L315)<br><code>theorem power_reduced {x : Pair} (h : Reduced x) (d : Nat) : Reduced (powerPair x d)</code> | [10](F18.pdf#page=10) | `r2.xhtml` |
| [F18.unit_height](F18.lean#L319)<br><code>theorem unit_height {x : Pair} (h : Reduced x) : rawHeight x = x.2</code> | [10](F18.pdf#page=10) | `r2.xhtml` |
| [F18.height_power](F18.lean#L323)<br><code>theorem height_power {x : Pair} {d : Nat} (h : Reduced x) (hd : 1 ≤ d) : graphHeight x d = x.2 ^ d</code> | [10](F18.pdf#page=10) | `r2.xhtml` |
| [F18.reduce_first](F18.lean#L346)<br><code>theorem reduce_first : Same (4, 6) (2, 3) ∧ ¬ Reduced (4, 6) ∧ Reduced (2, 3) ∧ graphHeight (4, 6) 2 = 36 ∧ graphHeight (2, 3) 2 = 9</code> | [10](F18.pdf#page=10) | `r2.xhtml` |
| [F18.square_cutoff](F18.lean#L366)<br><code>theorem square_cutoff (q T : Nat) : q * q ≤ T ↔ q ≤ Nat.sqrt T</code> | [11](F18.pdf#page=11) | `r2.xhtml` |
| [F18.parabola_cutoff](F18.lean#L378)<br><code>theorem parabola_cutoff {x : Pair} (h : Reduced x) (T : Nat) : graphHeight x 2 ≤ T ↔ x.2 ≤ Nat.sqrt T</code> | [11](F18.pdf#page=11) | `r2.xhtml` |
| [F18.mem_row](F18.lean#L424)<br><code>theorem mem_row (x : Pair) (q : Nat) : x ∈ row q ↔ x.2 = q ∧ x.1 ≤ x.2 ∧ Nat.Coprime x.1 x.2</code> | [12](F18.pdf#page=12) | `r3.xhtml` |
| [F18.row_nodup](F18.lean#L435)<br><code>theorem row_nodup (q : Nat) : (row q).Nodup</code> | [12](F18.pdf#page=12) | `r3.xhtml` |
| [F18.mem_rows](F18.lean#L458)<br><code>theorem mem_rows (x : Pair) (n : Nat) : x ∈ rows n ↔ Reduced x ∧ x.2 ≤ n</code> | [13](F18.pdf#page=13) | `r3.xhtml` |
| [F18.search_exact](F18.lean#L480)<br><code>theorem search_exact (x : Pair) (T : Nat) : x ∈ search T ↔ Reduced x ∧ graphHeight x 2 ≤ T</code> | [13](F18.pdf#page=13) | `r3.xhtml` |
| [F18.rows_nodup](F18.lean#L505)<br><code>theorem rows_nodup (n : Nat) : (rows n).Nodup</code> | [14](F18.pdf#page=14) | `r3.xhtml` |
| [F18.search_nodup](F18.lean#L517)<br><code>theorem search_nodup (T : Nat) : (search T).Nodup</code> | [14](F18.pdf#page=14) | `r3.xhtml` |
| [F18.search_unique](F18.lean#L520)<br><code>theorem search_unique {x y : Pair} {T : Nat} (hx : x ∈ search T) (hy : y ∈ search T) (he : Same x y) : x = y</code> | [14](F18.pdf#page=14) | `r3.xhtml` |
| [F18.small_search](F18.lean#L539)<br><code>theorem small_search : search 0 = [] ∧ search 15 = [(0, 1), (1, 1), (1, 2), (1, 3), (2, 3)] ∧ search 16 = search 15 ++ [(1, 4), (3, 4)] := by have h0 : Nat.sqrt 0 = 0 := by have := (square_cutoff 1 0).mpr omega have h15 : Nat.sqrt 15 = 3 := by have h := (square_cutoff 3 15).mp (by decide) have k := (square_cutoff 4 15).mpr omega have h16 : Nat.sqrt 16 = 4</code> | [15](F18.pdf#page=15) | `r3.xhtml` |
| [F18.row_bounds](F18.lean#L583)<br><code>theorem row_bounds {q : Nat} (hq : 1 ≤ q) : 1 ≤ (row q).length ∧ (row q).length ≤ q + 1</code> | [16](F18.pdf#page=16) | `r4.xhtml` |
| [F18.length_step](F18.lean#L595)<br><code>theorem length_step (n : Nat) : (rows (n + 1)).length = (rows n).length + (row (n + 1)).length</code> | [16](F18.pdf#page=16) | `r4.xhtml` |
| [F18.rows_bounds](F18.lean#L619)<br><code>theorem rows_bounds (n : Nat) (hn : 1 ≤ n) : n + 1 ≤ (rows n).length ∧ (rows n).length ≤ n * n + 1</code> | [16](F18.pdf#page=16) | `r4.xhtml` |
| [F18.count_bounds](F18.lean#L632)<br><code>theorem count_bounds (T : Nat) (hT : 1 ≤ T) : Nat.sqrt T + 1 ≤ count T ∧ count T ≤ T + 1</code> | [17](F18.pdf#page=17) | `r4.xhtml` |
| [F18.beats_fourth_root](F18.lean#L667)<br><code>theorem beats_fourth_root (C B : Nat) : ∃ s : Nat, B ≤ s ^ 4 ∧ C * s &lt; count (s ^ 4) := by let s := C + B + 1 have hs : 1 ≤ s := by omega have hT : s ≤ s ^ 4 := by have h := Nat.pow_le_pow_right hs (show 1 ≤ 4 by decide) rw [Nat.pow_one] at h exact h have hsquare : s * s ≤ Nat.sqrt (s ^ 4)</code> | [18](F18.pdf#page=18) | `r4.xhtml` |
| [F18.powerSearch_exact](F18.lean#L748)<br><code>theorem powerSearch_exact (d T : Nat) (x : Pair) (hd : 1 ≤ d) : x ∈ powerSearch d T ↔ Reduced x ∧ graphHeight x d ≤ T</code> | [20](F18.pdf#page=20) | `r5.xhtml` |
| [F18.powerSearch_nodup](F18.lean#L760)<br><code>theorem powerSearch_nodup (d T : Nat) : (powerSearch d T).Nodup</code> | [20](F18.pdf#page=20) | `r5.xhtml` |
| [F18.cubic_at_twenty_seven](F18.lean#L763)<br><code>theorem cubic_at_twenty_seven : (powerSearch 3 27).length = 5</code> | [20](F18.pdf#page=20) | `r5.xhtml` |
| [F18.powerSearch_height_mono](F18.lean#L797)<br><code>theorem powerSearch_height_mono {d T U : Nat} {x : Pair} (hd : 1 ≤ d) (hTU : T ≤ U) (hx : x ∈ powerSearch d T) : x ∈ powerSearch d U</code> | [21](F18.pdf#page=21) | `r6.xhtml` |
| [F18.powerSearch_degree_anti](F18.lean#L803)<br><code>theorem powerSearch_degree_anti {d e T : Nat} {x : Pair} (hd : 1 ≤ d) (hde : d ≤ e) (hx : x ∈ powerSearch e T) : x ∈ powerSearch d T</code> | [21](F18.pdf#page=21) | `r6.xhtml` |
| [F18.powerSearch_at_power](F18.lean#L837)<br><code>theorem powerSearch_at_power (d N : Nat) (x : Pair) (hd : 1 ≤ d) : x ∈ powerSearch d (N ^ d) ↔ x ∈ rows N</code> | [22](F18.pdf#page=22) | `r7.xhtml` |
| [F18.settles_constant](F18.lean#L883)<br><code>theorem settles_constant {P : Nat → Prop} (h : Settles P) : ∃ a, ∀ j, a ≤ j → (P j ↔ P a)</code> | [23](F18.pdf#page=23) | `r8.xhtml` |
| [F18.finite_tests_settle](F18.lean#L890)<br><code>theorem finite_tests_settle (tests : List (Nat → Prop)) (h : ∀ P ∈ tests, Settles P) : ∃ a, ∀ P ∈ tests, ∀ j, a ≤ j → (P j ↔ P a)</code> | [23](F18.pdf#page=23) | `r8.xhtml` |
| [F18.no_common_threshold](F18.lean#L908)<br><code>theorem no_common_threshold : ¬ ∃ a : Nat, ∀ k j : Nat, a ≤ j → (j = k ↔ a = k)</code> | [23](F18.pdf#page=23) | `r8.xhtml` |
