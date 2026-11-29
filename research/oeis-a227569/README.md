# oeis-a227569: dead-end report

Problem: https://lefttosolve.com/p/oeis-a227569. The catalogue statement says no two complementary strictly increasing
sequences a, b partitioning the positive integers satisfy F(a) + F(b) = 2, where F(a) = Σₙ 1/(a₀⋯aₙ).

Status: **not settled**. The conjecture is almost certainly false, but a disproof needs an infinite "never stalls"
property of an explicit chaotic Engel-type digit process, which we could not prove. Produced on 2026-11-29 by
alternating rounds of Codex (gpt-6.2-astra) and Claude (Fable 5.2, Opus 5.5).

## Lean-checked results (axioms: propext, Classical.choice, Quot.sound only)

`lean/PrefixReduction.lean` imports `OMAStatements.S_oeis_a227569`:

- `A227569.disproof_iff_survival`: the statement is false iff for every n there is a 2-colouring of 1..n with
  prefix products P, Q and partial-sum numerators U, V (sums U/P, V/Q) such that
  `0 ≤ R := 2PQ − UQ − VP` and `n·R ≤ P + Q`. This works by compactness, and both colours are infinite (by rationality
  plus tail bounds).
- `A227569.reaches_bound`: such survivors exist for every n ≤ 10^180, by a sparse-digit certificate with dense
  blocks skipped.

`lean/GreedyReduction.lean` (imports PrefixReduction):

- Start at n = 8 with (P, Q, R) = (3, 13440, 477); for t = n + 1 set
  (P, Q, R) ↦ (tP, Q, tR − Q) if tR ≥ P + Q (t sparse), else (P, tQ, tR − P) (t dense).
- `A227569.Greedy.dense_iff_product` and `disproof_of_seed3`: if P_n < n·Q_n for all n ≥ 8, the conjecture is
  false.

`lean/AxiomAudit.lean` prints the axioms.

## Computational picture (exact integer arithmetic; not kernel-checked beyond 10^180)

- WLOG 1 ∈ a. Exhaustive exact search: exactly 12 surviving prefixes at every depth from 7 to 30000, each with
  exactly one child, giving 6 candidates up to moving 1. Each candidate is a sparse set plus its complement:
  {2,3,7,1171,1362,2228,9816,…}, {2,3,5,22,51,104,1442,…}, {2,8,67,91,264,2707,…},
  {3,29,36,42,183,773,29732737,…}, {4,5,49,106,154,195,2309,…}, {4,6,15,23,29,61,976,…}.
- `scripts/certify/certify.cpp` and `cert_raw.cpp` (GMP, both interval endpoints checked) follow all six branches for
  about 3,500 further forced sparse digits, the largest about 1,516 decimal digits. Uniqueness and existence hold for
  8 ≤ n < 10^1480.
- The dense side has a closed form, with sparse digits s₁ < s₂ < …, π_k = s₁⋯s_k and T(s) = Σ_{m>s} 1/m!:
  F(D) = e − 1 − Σ_j π_{j−1}(1/s_j! − (s_j − 1)T(s_j)). The stall condition is frac(Q/R) < 1/(t+1), with
  t = ⌊Q/R⌋ + 1.

## Why it is a dead end

- Reachable sums form a Cantor-like set with gaps of relative width about 1/t at sparse digit t, so IVT or
  compactness arguments over families fail. The paths are forced, with no branching anywhere in [1.72, 2.06]
  (360-target sweep).
- The window position θ at each sparse digit is statistically uniform and uncorrelated over 4,409 digits
  (KS·√n = 0.60). The map is about Y ↦ Y/(⌈Y⌉ − Y), full-branch and expanding, so there is no trapping region.
- `P_n < n·Q_n` is a lagging symptom of the same question, not an easier one. In a control family (same P, Q, all
  R in 1..1679), 11% stall, including at astronomically large Q/P. No gcd or divisibility structure was found.
- A stall only needs approximation weaker than Dirichlet's bound, so irrationality measures of e cannot exclude it.
- Proving the statement true needs all six orbits to stall. Heuristic failure probability beyond the certified
  range is below 10^-1480.

Open lead (low odds): an exact renormalisation between two sparse times on one branch. Prefixes {2,3,5} and {4,5}
share R/P = 11/5 at depth 8; the equality persists through depth 21 and breaks at 22.

## Files

- `ROUND2.md`: the prover's round-2 report.
- `scripts/dfs`: the first exact search.
- `scripts/round1`: orbit trace, uniformity statistics, target sweep, closed-form check.
- `scripts/round2`: exact trace with θ, control family, gcd probe.
- `scripts/certify`: GMP certifiers and their outputs, greedy recurrence, gap and coupling tests.
