# Partial results for the A004290 record conjecture

The [OEIS statement](https://oeis.org/A004290) asks whether each positive
integer n < 10^k − 1 has a positive multiple with only decimal digits 0 and 1,
strictly below the repunit of length 9k.

## Moduli immediately below a power of ten

For every integer offset a from 2 to 9 and every k ≥ 5, the modulus 10^k − a
has a positive 0/1 multiple of at most 4k digits.

In each row below, every coefficient is a sum of distinct powers from
1, a, a², and a³. Start with the displayed suffix, ordered from the units
position upward. Use the repeated coefficient c for all remaining positions
through position k−1.

| a | c | Suffix coefficients |
|---|---:|---|
| 2 | 9 | 8 |
| 3 | 36 | 28 |
| 4 | 81 | 64, 80 |
| 5 | 126 | 30, 130 |
| 6 | 36 | 6, 37 |
| 7 | 351 | 57, 57, 1, 399, 350 |
| 8 | 513 | 584, 576, 512, 512 |
| 9 | 9 | 1 |

For each row, 9 divides c and the suffix satisfies
`sum_i (c_i − c) 10^i = −(c/9)(a−1)`.
Consequently `sum_{i<k} c_i 10^i = (c/9)(10^k−a)`. Replacing every term
a^j 10^i by 10^(jk+i) preserves the residue modulo 10^k−a. The exponents
jk+i are all distinct and lie between 0 and 4k−1.

For k ≥ 19 these examples fall outside the period and repunit cases.
Suppose the modulus divides 10^h−1 for any 1 ≤ h ≤ 9k. Write h=qk+r
with q≤9 and r<k. Then a^q 10^r−1 is positive and must equal
m(10^k−a), with 1 ≤ m ≤ a^9 since 10^r≤10^(k−1). Rearranging shows
that 10^r divides 1−ma. The latter is nonzero and has absolute value
less than a^10 < 10^10. Hence r≤9, so a^q 10^r−1 < 10^18 < 10^k−a,
a contradiction.

## Exact criterion for a family of divisors of 10^t−1

Let d≥11 be coprime to ten and put s=floor(log10 d). Let t be a multiple of
the order of 10 modulo d with t>9s. Put n=(10^t−1)/d and k=t−s. Then
n<10^k−1. Indeed d≥10^s+1 and t>9s imply
d(10^(t−s)−1)≥(10^s+1)(10^(t−s)−1)>10^t−1.

A 0/1 multiple of n with at most 9k digits exists exactly when some j/d,
1≤j<d, has no 9 among its first 9s decimal digits. To see this, take the
count of selected positions in each residue class modulo t. There are
8+1 available positions in each of the lower t−9s classes and 8 in each
of the upper 9s classes. Thus the resulting t-digit decimal number x,
including leading zeros, has its top 9s digits at most 8. The stacked
number has the same residue as x modulo n, and every x within these digit
capacities can be stacked. Positivity and x<10^t−1 force x=j(10^t−1)/d
for a positive j<d. Its t-digit expansion is a decimal repetend of j/d.

The 9k-digit repunit itself is never such a multiple. If it were,
n would divide 10^g−1 for g=gcd(t,9k)=gcd(t,9s)≤t/2. But, using
d<10^(s+1) and t>9s, we have n>10^(t/2)−1. Hence the length criterion
gives the strict inequality in the conjecture.

The scratch program cofactors.cpp verified the rational-digit criterion
for every d≤1,000,000 in its domain, using exact modular arithmetic. This
covers unbounded t for each checked d. A single d failing this criterion
would give an infinite family of counterexamples. The general criterion
and the full record conjecture remain open here.

If n divides (10^t−1)/11 for even t, the digit stack for
5(10^t−1)/11 has decimal columns taken from the repeating block 45.
It gives a nonzero 0/1 multiple of n with at most 5t digits and with
zero bits in the stack of length 5t. In particular 5t≤9k suffices.

## Growing offset families from repunit products

Write B=10^h and R=(B−1)/9.

1. For every nonzero h-digit binary word b, the modulus n=B−9b lies
   strictly below B−1. The exact identity Rn=B(R−b)+b is a two-block
   concatenation because R−b is the digitwise complement of b. It
   gives a positive multiple with at most 2h digits. Taking the units
   digit of b to be 1 gives coprime moduli.
2. For h-digit binary words p and b, suppose every 1 of b also occurs
   in p, and p<R. Then n=B(1+9p)+(1+9b) is positive and below B²−1.
   The exact identity
   `Rn = B²p + B(R−p+b) + (R−b)`
   is a three-block concatenation. The middle block is binary because
   the positions of b and R−p are disjoint. If the units digit of b
   is 0, then n is coprime to ten. The unrestricted higher columns
   each have three choices for (p,b), the units column has two, and
   p=R excludes 2^(h−1) choices. Since both ordinary base-B blocks
   1+9p and 1+9b are below B, this gives precisely
   2·3^(h−1)−2^(h−1) distinct coprime moduli for each h. The witness
   has at most 3h digits. The case p=R−1 and b=0 gives
   n=10^(2h)−9·10^h+1 for every h≥1.

The construction reflects the exact condition for a decimal binary word
of length at most ℓh, for ℓ≤9, to be divisible by R_h. Group its bits into
ℓ padded blocks of h digits. The sum of those blocks is congruent to the
original number modulo R_h, and each decimal column sums to at most ℓ≤9,
so there are no carries. A multiple of R_h in [0,ℓR_h] is tR_h for
some t≤ℓ and has digit t in every column. Thus divisibility by R_h is
equivalent to a uniform bit count across columns. As a consequence, if
h≥k, 0<n<10^k−1, and R_h n is binary, then n=1+9q for an h-digit binary
word q. Indeed R_h n has at most 2h digits. A column count of two would
force both blocks to equal R_h and n=10^h+1. A column count of one gives
the two-block complement construction, and is also sufficient.

The two- and three-block constructions were replayed with the Lean
kernel in ComplementProduct.lean. The existing exact anchor proof was
also replayed against the upstream definition in ExactAnchor.lean.
