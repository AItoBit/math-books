# Editorial standards for curriculum books

Write each volume in English as a textbook that can be read in order.
Name its expected mathematical background at the start and give a compact
review of the prerequisite ideas that the book relies on. Define new
notation when it first appears. Within a volume, introduce every concept
before its first substantive use.

Open each chapter with a mathematical question and a worked example
that gives the reader something concrete to test. Develop the statements
from that example and put the main proof idea in words before the technical
details. Explain the use of each important hypothesis, especially when a
small counterexample shows what happens without it. Use transitional prose
to connect results and make the chapter read as a single argument.

Pair each textbook theorem with a complete natural-language proof and a
corresponding Lean 4 declaration. Introduce formal notation and tactics at
their first use. Provide exercises that progress from checking definitions
to synthesizing results, with hints and complete solutions. Verify the
Lean formalizations in the repository's pinned environment without
unfinished proofs or new axioms. Inspect axiom reports for the chapter's
central results.

Use the same manuscript for the Verso, EPUB, and PDF editions. Compare
statements, examples, formulas, and code listings in the three outputs.
Check navigation and downloads after publication. The page target in the
curriculum CSV applies to the final PDF. Fill that space with mathematical
development, examples, and practice. Label interim chapters and downloads
as drafts until the complete volume meets those checks.
