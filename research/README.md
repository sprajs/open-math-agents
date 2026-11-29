# Proof research from the project worktrees

This branch preserves mathematical source from the local worktrees as of 29 November 2026. It includes earlier approaches, search programs, certificate generators and timing experiments. Some use placeholders or native evaluation for development. Each submission to Left to Solve is a separate one-file change and has its own kernel verdict.

| Topic | Source and scope |
| --- | --- |
| Erdős 643 | [Small ground sets](project/new-geometry/SmallGround.lean) and [the boundary at twice the set size](project/new-geometry/Boundary.lean) give exact thresholds in those regimes. |
| Erdős 396 | [Carry bounds](project/new-proofs/CarryBound396.lean) constrain prime powers in a witness to central binomial divisibility. |
| A004290 | [Three families](project/open-digit-continued/ConjectureCases.lean), [near-decade moduli](project/open-digit-attempt/NearDecade.lean), [decimal padding](project/open-digit-attempt/Padding.lean) and [construction notes](project/sol-open-digits/results.md). |
| Erdős 23 | [Cut bound and residual cases](project/astra-erdos23/Residual.lean). The one-file reduction and two checked companion proofs are linked in [upstream PR 57146](https://github.com/lefttosolve2/open-math-agents/pull/57146). |
| Green 14 | [Alternative two-case decomposition](green-worktree/late/split/check) for the target of [upstream PR 55912](https://github.com/lefttosolve2/open-math-agents/pull/55912). Both certificates and the reduction passed the local project checker. |

The two source trees preserve their original working-directory layout. Most scripts were written to run with the original project checkout and its pinned Lean dependencies. The official examples are under the upstream repository’s proofs and reductions directories.

The [upstream submission inventory](submissions.md) links the proof branches, pending dependencies and pull requests.
