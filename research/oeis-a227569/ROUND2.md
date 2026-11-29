# A227569, prover round 2

No complete proof or disproof. The new checked reduction is GreedyReduction.lean. The exact axiom audit is in axioms.txt. All computations below used integer or rational arithmetic. Displayed decimal distances are rounded after the tests.

## A single integer recurrence suffices

Give the name sparse to one side permanently. After assigning 1 through n, let P and Q be the sparse and dense products, S the sum of the two partial series and R=PQ(2-S). Start with the sparse set {3} in 1 through 8. This gives (P,Q,R)=(3,13440,477). For t=n+1, run forever by the following rule.

* If tR ≥ P+Q, replace (P,Q,R) by (tP,Q,tR-Q).
* Otherwise replace it by (P,tQ,tR-P).

The following **single explicit inequality** would disprove the OEIS conjecture.

    For all n ≥ 8, P_n < n Q_n.

This is theorem disproof_of_seed3. Its only axioms are propext, Classical.choice and Quot.sound. The same sufficient condition works with five other seeds. It is an equivalence for success of this fixed greedy orbit, rather than a necessary condition on all possible solutions.

The algorithm reserves 1/(nQ) for the unassigned dense digits, so nR ≥ P is invariant. On a dense choice at t, t R_new < Q_new. Thus every dense choice gives an actual survivor of the Lean predicate. Unboundedly many dense choices suffice by the round-1 compactness theorem. If P_n ≥ nQ_n ever holds, the reserve implies R_n ≥ Q_n, hence (n+1)R_n ≥ P_n+Q_n. The sparse choice preserves P_(n+1) ≥ (n+1)Q_(n+1). Conversely an eventually all-sparse path has fixed Q and eventually P_n ≥ nQ. The entire equivalence between unboundedly many dense choices and the displayed product inequality is Lean-checked in dense_iff_product.

Equivalently the product target is P_n² < n n!, since PQ=n!. A dense choice anywhere in each successive dyadic block is already sufficient. In fact if everything in (n,2n] goes sparse, the product ratio at 2n is (P_n)² binom(2n,n) ≥ 2n for n≥2, which triggers permanent saturation. This binomial observation is on paper.

An exact-target control explains why initial reserve and imbalance alone cannot prove the inequality. The additional raw survivor with sparse set {2,3} through 7 also satisfies the reserve. It has no raw child at 8, the integer policy takes every digit starting with 8, and permanent saturation is certified before digit 12.

## Forcedness of finite survivors

With 1 fixed on one side, raw counts for n=2,...,8 are 2,4,6,8,10,14,12. Through 30,000 the raw width stays 12 after depth 8 and no parent has two children. The two extra depth-7 words have the other color equal to {2,3} or {4,5,6,7}. Both have R=120 and products 6,840 in some order. At t=8 the largest permissible tR for either child is 846+840/8=951, below 960. See audit.cpp, audit.txt and exact.py.

The GMP certificate also certifies raw uniqueness and existence at every intermediate cutoff, even for a finite word which need not have an infinite extension. Here is the argument behind cert_raw.cpp. At a certified cutoff D use q=Q_D, u=R_D, e=P_D. Given a finite survivor at level N≥D, the compatible sparse coordinate x from the round-1 fits_prev/feasible_of_allowed lemmas obeys (u-e)/q ≤ x ≤ u/q. If

    t(u-e)>q and (t-1)u<q,

then 1/t < x < 1/(t-1). A sparse digit d actually occurring by N must, if it is the first after D, satisfy 1/d ≤ x ≤ (d+1)/d². Omitting all through N gives x ≤ 1/N. These alternatives uniquely fix the prefix up to min(t,N). At t update (u,e) to (tu-q,te) and normalize the sparse coordinate to tx-1.

For existence, assign precisely these sparse digits. At a cutoff before the next forced t, P_current(2-S_current) lies between (u-e)/q and u/q, including the partial dense contribution since D, which is at most 1/Q_D before rescaling. The two strict inequalities above therefore imply positivity and n P_current(2-S_current) < 1 through t-1, sufficient for raw survival. The same reasoning covers each successive cutoff upgrade.

After fixing the side of 2 as well, the six certified paths through 500,000 give 3,435 to 3,540 further sparse digits each. The common lower bound is raw uniqueness per canonical seed at every cutoff 8 ≤ n < 10^1480. See cert_raw.txt. In particular there is no second finite word available on one of these branches in this range. This larger certificate is an independent GMP computation with the preceding paper argument. Round 1's kernel-checked finite range remains n ≤ 10^180.

The last product-order crossing and the last failure of Q_n ≥ (n+4)P_n both happen by 7 when the smaller product is tracked. Exact enumeration checks this through 2,000. Every successive certified sparse gap after 2,000 is at least 3, with the intermediate cutoff at 500,000 also covered (roles.txt, cert_raw.txt). For t≥s+3 the product ratio at the sparse digit grows by at least (t-2)(t-1)/t. This maintains Q_t ≥ (t+4)P_t starting from s≥8, and dense steps also maintain it. Hence no role change occurs in the common certified range.

The integer recurrence agrees with these paths throughout that range. While Q≥P, if at least one child is raw-allowed it chooses a raw-allowed child. Below the threshold, the dense child satisfies the reserve and the raw upper bound. Above it, the allowed upper endpoint for tR on the sparse child is P+Q+Q/t, at least the dense child's P+Q+P/t, and the sparse lower bound holds. Uniqueness now applies.

## Why changing a dense block gives no local freedom

Set H_t=t! times the sum of 1/m! over m>t, and write a=1/P and b=1/Q. After assigning digit t, a successor tail on either side is at most its weight times H_t. The overall minimum for any two weights is the smaller weight times H_t, approached by assigning the whole subsequent tail to that side. For the lower bound, each digit contributes at least the smaller weight divided by the product of every intervening digit.

For Q ≥ (t+3)P, the lowest possible future total after a sparse choice at t is a/t+b H_t. The highest after a dense choice is at most a H_t+b(1+H_t)/t. The first is strictly larger, since H_t < (t+2)/(t+1)² and hence 1+H_t/(1-t H_t) < t+3. The bound on H_t follows by taking the first denominator t+1 and geometrically bounding the remaining tail by 1/(t+1). Thus no later block reassignment can make both choices valid for the same target in this regime.

The exact maximum is also constructive. At each digit t give it to the higher current weight. To prove this, compare states (a,b/t) and (b,a/t), for a≥b, after relabeling. The advantage in subsequent contributions of the former state over the latter is at most (a-b)H_t by copying the same continuation. The immediate advantage of giving t to the heavier side is (a-b)/t. This proves optimality on every finite horizon and then in the limit. After an initial run, the optimal schedule alternates. The exact search in extremal.py compared all words against this rule at 1,920 choices of horizon and weight ratio.

There are explicit rational holes near 2, relative to an individual prefix. At sparse digit t, let c=S+1/(Pt) with S the sum through t-1. For Q/P≥t²+3t+3 the entire dense child has maximum below c by the preceding upper bound, and the sparse child has infimum above c. On the {3,29,36,42,183} sparse prefix through 772, t=773 gives such a c just 1.807438342019017e-18 below 2. The exact tests, gap.py and integer_greedy.py, give last dense choice 773 for that target and permanent saturation at cutoff 1396. This is a branch-specific hole.

## Algebraic structure

Write B for the value with the current sparse prefix fixed and everything afterwards dense, and z=P(2-B). On inserting t as the next sparse digit the exact new coordinate is

    z' = t z - 1 + t P² K(t),
    K(t) = [1-(t-1)H_t]/t!.

Indeed the dense-side loss is P K(t) and the sparse-side gain is 1/(Pt). Exact finite-horizon versions (truncate H_t at the same terminal factorial throughout) matched direct evaluation for all 131,072 words with fixed 1 through horizon 18, and all 2,048 at horizon 12. This formula uses a different baseline from the adviser's recurrence.

Two of the six branches have exactly the same (2-B)/P, since that quantity equals (R/P-H_n)/n!. At 8 the branches {2,3,5} and {4,5} have (P,R)=(30,66) and (20,44), both with R/P=11/5. The normalized z values are therefore in ratio 9/4. The equality persists to 21 and breaks when the first branch inserts 22. No other such pairwise equality occurs from 8 through 2,000, by coupling.py. No explicit infinite sequence resulted.

The next question I would give the adviser is whether the integer recurrence from (3,13440,477), or one of the five alternative seeds, must take a dense step in arbitrarily large dyadic blocks. There is no unknown real target coordinate or rounding convention in this question. The nearby rational failure and the actual failed depth-7 seed are controls for proposed invariants. A positive answer for any one seed closes the original problem through the checked reduction.

There is an exact one-cutoff test for a proposed final dense digit. After any cutoff d with products P,Q and sum S, set L to the least m≥d with (m−1)! ≥ Q². If all remaining choices are sparse, the reserve baseline at m is

    B_m = S + Q sum_{j=d+1}^m 1/j! + 1/(mQ).

Its next increment is Q/(m+1)! − 1/[Q m(m+1)], positive exactly when (m−1)! < Q². Consequently B_L is the maximum along the entire proposed continuation. The integer policy takes every remaining digit sparse exactly when B_L ≤ 2, with 2 replaced by the target for rational controls. This is an explicit rational factorial-sum inequality for any hypothesized last dense digit. In particular, the desired product inequality is equivalently Q_n² > (n−1)!. See barrier.py. The depth-7 failed seed crosses at L=11, the 773 rational-hole control at L=1396. At cutoff 772 on the genuine 2 branch, the barrier test rules out saturation.
