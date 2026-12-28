# F21 · Algorithmic Randomness

## Starting point and goal

On 28 December 2026, main at f08a2dd contained a four-chapter working edition with 18 PDF pages and 24 named proofs. The existing F21 proof checker found all 24 bodies in both reading editions, in source order. No separate open F21 PR was found. Preserve those arguments, then develop the infinite theory. The curriculum row sets 350 printed pages. F5 is Computability and P3 is Probability Theory.

## Reading order and editorial budgets

These budgets include proofs, worked problems and graphics. They are planning estimates. The measured count belongs in the edition manifest.

| Chapters | Question | Depends on | Pages |
|---|---|---|---:|
| Front | What counts as evidence for an individual sequence? | F5, P3 | 8 |
| 1–4 | How do prefixes, first crossings and fair prices agree? | Finite trees and induction | 40 |
| 5–7 | What information about an open event is available at a finite stage? | 1–2, F5, P3 | 38 |
| 8–9 | Can we test all programs, including defective proposals? | 5–7 | 27 |
| 10–12 | Which statistical laws and capital bounds hold on a single path? | 3–4, 8–9 | 40 |
| 13–16 | Can description length detect every effective null set? | 1, 6–9, F5 | 55 |
| 17–19 | Can halting information be random? What changes with computable budgets? | 8, 12–16 | 38 |
| 20–23 | What does a second sequence reveal? Which transformations preserve randomness? | 6–9, 15 | 51 |
| 24–26 | How much information can survive sparse restraints, a change of law or an oracle? | 10–11, 14–16, 20–23 | 37 |
| Reader references | Proof methods, glossary, bibliography, problems, declarations | All chapters | 16 |
| Total | | | 350 |

## Verification plan

Keep one Lean 4 manuscript and its identical reading copy. Check finite and abstract results with the pinned Lean compiler, compare the printed statements and code, and record the axiom output. Test finite examples by enumeration independently of the proofs. Record any unformalized mathematical steps explicitly. Use a separate, integrated site build to check the published artifacts. No chapter count or passing build certifies the full mathematical scope.
