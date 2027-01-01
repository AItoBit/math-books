# C26 · Finite uniform blocks

The [checked supplement](C26UniformBlocks.lean) treats the finite-word versions of Chapter 21.5–21.8. The sample space is the list of all words of a fixed length over an alphabet. Each occurrence receives equal weight. For a distinct-label alphabet this agrees with the uniform law on words.

## Counting a block

For each of the n positions, a Boolean test admits exactly the labels in the filtered alphabet. The existing word restriction theorem identifies the accepted words with all words over that filtered alphabet. Their count is the filtered alphabet length raised to n. Dividing by the total count gives the n-th power of the admitted fraction.

The declarations `block_count` and `block_mass` give the count and rational mass. The algebraic identity also holds for empty alphabets under Lean's totalized division. A probability interpretation requires a nonempty sample space.

## Conditioning on a prefix

Choose a history predicate on words of length m and a label test for the next n positions. The window sample space is the Cartesian product of the two word lists. The accepted pairs have the product of the two accepted counts. Dividing by the full count gives the history mass times the block mass.

The declarations `product_count`, `history_block_count`, `mass_factor` and `history_block_mass` establish these steps. The result is a joint mass identity. A conditional probability requires a history of positive mass.

## Example

With four labels, two of which pass the test, a block of three has 8 accepted words out of 64. Its mass is 1/8. If a prefix event has mass 1/4, the joint event has mass 1/32.

## Verification and scope

Run `python3 check_uniform_blocks.py` from this directory after fetching the pinned Mathlib cache. The script builds the finite-word dependencies and checks the axioms of every theorem in the supplement. The [CI workflow](../../../../.github/workflows/check-c26-uniform-blocks.yml) repeats the check.

The general measure-theoretic versions, infinite paths and stopping-time measurability in Chapter 21 remain open in the companion audit.

## First hits

The set of labels observed before time n is the image of the first n indices. Adding one index inserts at most one label. The first-hit predicate requires that the target count is reached and that all earlier counts are smaller. The supplement proves monotonicity of the seen sets, the insertion rule, dependence on the prefix, uniqueness of the first hit, equality of the hit count with the target and existence whenever the target is reached. These are the deterministic components of Chapter 21.19–21.24. They do not establish measurability or almost-sure occurrence.
