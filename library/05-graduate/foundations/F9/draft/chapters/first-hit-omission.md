# F9 · Integration record for Sections 16.35–16.42

The authoritative text and Lean source now live in [the main Forcing manuscript](../../../../../../MathBooks/Forcing.lean). The [edition audit](../../../../../../curriculum/05-graduate/F9-forcing/audit.json), [print and digital formats](../../../../../../curriculum/05-graduate/F9-forcing/) and [obligation ledger](../obligations.tsv) describe the same 510-page edition. The imported block adds 19 inventoried obligations, 16 audited declarations and two exercises. The integrated ledger identifies 1,186 obligations and links them to 1,115 declarations.

## Evidence

- [Print and digital review run](https://github.com/AItoBit/math-books/actions/runs/53183085250) compiled the proofs with Lean 4.36.0, audited dependencies, checked the EPUB with EPUBCheck 5.4.0, and compared the 520 listings in PDF, EPUB, HTML and native Verso.
- [Import and print-review run](https://github.com/AItoBit/math-books/actions/runs/53188335810) verified the file set and each edition digest. It rendered 24 affected pages for visual inspection.
- [Review record](../../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) distinguishes the author review from independent verification of the full text.

Replay the commands in the [authoring record](../README.md) on the integrated branch. The repository checks already reported the same stale index failures on main at `6ac2126` and on the draft. The publication workflow and public catalogue are unchanged by this draft integration.

## Next obligation

State precisely when a single pair can avoid selecting its shared value and distinguish a finite family of available companions from the infinitely many distinct companions in Section 16.41. Check the boundary of the prefix and all existence hypotheses for the candidate values. The joint closure premise in Section 16.27 and independent review of the full manuscript remain open.
