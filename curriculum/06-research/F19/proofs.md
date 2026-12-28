# F19 · Proof index

All 22 named theorem and lemma bodies below occur in full in both reading editions, in Lean source order. Select a name for the code or the page number for the printed proof. The last column gives the file in the EPUB spine.

Signatures use the local notation and variables of the linked section. The [Lean audit](axioms.txt) records the dependencies of each declaration. Text identity checks do not establish that all informal arguments have been formalized.

| Lean 4 declaration and local hypotheses | PDF | EPUB |
| --- | ---: | --- |
| [F19.ladder_separates](F19.lean#L79)<br><code>theorem ladder_separates (a : Fin n → X) (b : Fin n → Y) (h : ∀ i j, R (a i) (b j) ↔ i.val ≤ j.val) : Function.Injective a ∧ Function.Injective b</code> | [5](F19.pdf#page=5) | `r1.xhtml` |
| [F19.equality_stable](F19.lean#L107)<br><code>theorem equality_stable (X : Type) : Stable (@Eq X)</code> | [5](F19.pdf#page=5) | `r1.xhtml` |
| [F19.one_equality](F19.lean#L115)<br><code>theorem one_equality (X : Type) : Ladder (@Eq X) 1 ↔ Nonempty X</code> | [5](F19.pdf#page=5) | `r1.xhtml` |
| [F19.ladder_of_shattering](F19.lean#L171)<br><code>theorem ladder_of_shattering (h : Shatters R n) : Ladder R n</code> | [7](F19.pdf#page=7) | `r2.xhtml` |
| [F19.stable_nip](F19.lean#L177)<br><code>theorem stable_nip (h : Stable R) : NIP R</code> | [7](F19.pdf#page=7) | `r2.xhtml` |
| [F19.member_shatters](F19.lean#L196)<br><code>theorem member_shatters (n : Nat) : Shatters Member n</code> | [7](F19.pdf#page=7) | `r2.xhtml` |
| [F19.member_not_nip](F19.lean#L206)<br><code>theorem member_not_nip : ¬ NIP Member</code> | [7](F19.pdf#page=7) | `r2.xhtml` |
| [F19.member_unstable](F19.lean#L210)<br><code>theorem member_unstable : ¬ Stable Member</code> | [7](F19.pdf#page=7) | `r2.xhtml` |
| [F19.nested_omits_pair](F19.lean#L235)<br><code>theorem nested_omits_pair (h : Nested R) : ¬ Shatters R 2</code> | [8](F19.pdf#page=8) | `r3.xhtml` |
| [F19.threshold_nip](F19.lean#L262)<br><code>theorem threshold_nip : NIP Threshold</code> | [9](F19.pdf#page=9) | `r3.xhtml` |
| [F19.threshold_unstable](F19.lean#L269)<br><code>theorem threshold_unstable : ¬ Stable Threshold</code> | [9](F19.pdf#page=9) | `r3.xhtml` |
| [F19.threshold_one](F19.lean#L293)<br><code>theorem threshold_one : Shatters Threshold 1</code> | [9](F19.pdf#page=9) | `r3.xhtml` |
| [F19.restrict_sample](F19.lean#L302)<br><code>theorem restrict_sample {m : Nat} (le : m ≤ n) (h : Shatters R n) : Shatters R m</code> | [10](F19.pdf#page=10) | `r3.xhtml` |
| [F19.threshold_bound](F19.lean#L316)<br><code>theorem threshold_bound {m : Nat} (hm : 2 ≤ m) : ¬ Shatters Threshold m := by have nest : Nested Threshold</code> | [10](F19.pdf#page=10) | `r3.xhtml` |
| [F19.transpose_ladder](F19.lean#L344)<br><code>theorem transpose_ladder (h : Ladder R n) : Ladder (dual R) n</code> | [11](F19.pdf#page=11) | `r4.xhtml` |
| [F19.transpose_stable](F19.lean#L349)<br><code>theorem transpose_stable : Stable (dual R) ↔ Stable R</code> | [11](F19.pdf#page=11) | `r4.xhtml` |
| [F19.address_injective](F19.lean#L384)<br><code>theorem address_injective (m : Nat) : Function.Injective (address m) := by induction m with &#124; zero =&gt; intro s t _ funext i exact Fin.elim0 i &#124; succ m ih =&gt; intro s t eq have h := congrArg Fin.val eq simp only [address] at h have pair : (s 0 ↔ t 0) ∧ address m (fun i =&gt; s i.succ) = address m (fun i =&gt; t i.succ)</code> | [12](F19.pdf#page=12) | `r4.xhtml` |
| [F19.dual_shattering](F19.lean#L426)<br><code>theorem dual_shattering (m : Nat) (h : Shatters R (2 ^ m)) : Shatters (dual R) m</code> | [13](F19.pdf#page=13) | `r4.xhtml` |
| [F19.dual_nip](F19.lean#L451)<br><code>theorem dual_nip (h : NIP R) : NIP (dual R)</code> | [13](F19.pdf#page=13) | `r4.xhtml` |
| [F19.transpose_nip](F19.lean#L455)<br><code>theorem transpose_nip : NIP (dual R) ↔ NIP R</code> | [13](F19.pdf#page=13) | `r4.xhtml` |
| [F19.sample_stable](F19.lean#L487)<br><code>theorem sample_stable (h : Stable R) (f : U → X) (g : V → Y) : Stable (sample R f g)</code> | [14](F19.pdf#page=14) | `r4.xhtml` |
| [F19.sample_nip](F19.lean#L494)<br><code>theorem sample_nip (h : NIP R) (f : U → X) (g : V → Y) : NIP (sample R f g)</code> | [14](F19.pdf#page=14) | `r4.xhtml` |
