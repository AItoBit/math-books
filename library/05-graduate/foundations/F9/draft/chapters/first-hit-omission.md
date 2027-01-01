# F9 · Sections 16.35–16.42 · Working manuscript

Date: 1 January 2027. Authored against `8254be5b7a8c91098e44bfe229420addab8be7bb` on `books/f9-forcing`. The branch's integrated edition has 510 PDF pages, 512 sections, 158 exercises, 1,167 inventoried obligations and 1,099 Lean declarations. Its completed CI run is [52826420026](https://github.com/AItoBit/math-books/actions/runs/52826420026). The public edition has 163 pages through Section 8.42. The full draft remains open in [PR #113](https://github.com/AItoBit/math-books/pull/113).

This block contains eight sections, 19 new obligations, eleven proposed theorems and five definitions. Both exercises have two hints and a worked solution. Sections 16.41–16.42 test the criterion on an infinite family with no singleton blocks. The [Lean source](FirstHitOmission.lean) is the authoritative text for this increment. The [supplemental ledger](first-hit-omission.tsv) is separate until integration.

**Mathematical result.** For a value on the list, omission from some same-range continuation is equivalent to absence of a prefix contribution together with a finite collection of probes avoiding that value and meeting every still-unhit block containing it. The reverse implication inserts the probes before replaying the old list. The forward implication examines the prefix before the first occurrence of the omitted value. Section 16.40 tests the criterion on a singleton block. Only the transfer from evaluated lists to names uses uniform truth and closure under children.

**Verification.** A static check maps all 16 draft declarations to the ledger. An exhaustive small-model calculation tested 10,220 cases using universes of one to three values, every family on each universe and prefixes of length at most two. It checked the omission equivalence for every designated value. The finite calculation supplements the general proof.

The local executor remains unavailable. The branch-only [Lean run](https://github.com/AItoBit/math-books/actions/runs/53181177391) built the base module and reported five elaboration errors in the candidate. The follow-up makes the probe type universe-polymorphic, rewrites explicitly at the probe position, transfers equality of the ranges of values, and corrects the final disjunction and singleton arguments. The [second run](https://github.com/AItoBit/math-books/actions/runs/53181624606) eliminated all five earlier diagnostics. It flagged one new issue in the infinite example. The set-theoretic range is noncomputable, so its wrapper now explicitly says so. The manuscript is integrated with main at `6ac2126` in the draft branch, The [integrated index check](https://github.com/AItoBit/math-books/actions/runs/53182010842) failed on ten stale generated indexes, reporting the undergraduate A3 index first. The same run compiled the base Forcing module and stopped before compiling the candidate. The follow-up runs the index checks independently on both the integrated branch and main so the candidate's result is visible even if an index check fails. Axiom dependencies, full semantic review, typeset pages, native Verso, HTML and EPUB remain pending. The 510-page figure belongs to the last typeset edition. Neither the published catalogue nor the generated editions includes this block.

## Reproduce and integrate

From the repository root, using `lean-toolchain` and `lake-manifest.json`:

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/FirstHitOmission.lean"
```

Check the theorem statement about omission at each quantifier, especially the need for the candidate to occur in the range and the use of one finite probe list for all relevant blocks. Once the source compiles, move the eight sections into `MathBooks/Forcing.lean` immediately before the namespace ends. Incorporate the supplemental ledger and remove this transitional copy. Extend the proof map and subject and solution indexes. Budget eight content pages before layout review, using coordinated spreads to keep the listings readable and to preserve the 510-page target. Record the actual pages after rendering.

Run the F9 generator and its read-only audit, EPUBCheck, the repository folder and curriculum checks, and the full Verso build on a clean integration against the current main. Preserve the previous public checkpoint until the edition meets the release requirements. The new omission criterion concerns the value of one search for a fixed acceptance predicate. The simultaneous syntactic closure hypothesis in Section 16.27 remains unresolved.

## Related study edition

Main also stages a [working F9 study edition](https://github.com/AItoBit/math-books/tree/6ac21266a34802a103bfa05af451a7dfd7f8577f/editions/2026/F9) from Math 3.0 with four selected Lean results and an appendix of the repository's earlier F9 material. The present draft continues the existing graduate F9 edition. Keep the study links and attribution while reconciling catalogue entries for release. No proof or text from the study edition was added to these eight sections.

## Review artifacts

The branch-only workflow builds the candidate and checks its axiom dependencies. On success it assembles the proposed sections into a disposable checkout, runs the existing book generator and checks the resulting PDF, EPUB and HTML against the same source. The artifact includes the generated source and audit for comparison. Review artifacts do not replace the 510-page typeset draft or deploy to Pages. Record their measured page count before making a layout decision. Full repository and native Verso verification remain separate.

The [first render](https://github.com/AItoBit/math-books/actions/runs/53182410880/artifacts/18419545014) has 518 pages. Lean and the axiom audit passed for the 16 candidate declarations and the combined manuscript. The print and reader checks covered 520 sections, 1,186 inventoried obligations, 1,115 declarations, 4,919 reader anchors and 2,675 PDF links. EPUBCheck reported zero errors and warnings. The integrated curriculum checks reproduced the same failures as the main baseline. This render remains a review artifact.

The next layout run measures unused space in the existing PDF and selects facing spreads. Consecutive sections can share two pages when the estimates fit and the spread begins on an even page. The TeX build and listing checks verify the resulting placement. This preserves the prose and Lean listings at the existing font sizes. After the print and digital checks, build a scoped native Verso preview using the project's Lake target and compare its listings with the compiled source.
