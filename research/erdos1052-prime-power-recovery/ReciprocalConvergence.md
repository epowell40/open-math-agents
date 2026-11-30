# Convergence of the reciprocal square-root sums

For every unitary perfect `n`, let `P(n)` be the product of its repeated prime powers with their full exponents. In particular `P(90) = 9` and `P(6) = 1`. Summing `1/√P(n)` over all unitary perfect numbers gives a finite total. The sum of `1/√n` over the same numbers converges as well. The Lean statements quantify over all such numbers and require no extra hypotheses. Whether there are finitely many of the numbers themselves remains open. [Final theorems](NightRankConvergence.lean)

## The counting argument

1. For `k > 0`, the total number of solutions with at most `k` distinct primes is at most `2^(10(k+1)²)`. The proof follows the prime-divisor selection idea in Tang and Yang's Theorem 2. Their sharper published constant gives the separate bound of 469 on the first sum. Here the weaker count has its own complete Lean proof. [Tang and Yang, 2016](https://ccj.pku.edu.cn/Article/DownLoad?id=180787080&type=ArticleFile) · [Previous quantitative argument](RankCounting.md) · [Formal rank bound](NightRankEnvelope.lean)
2. To count the choices, group together all copies of each prime. Suppose some groups have been chosen, with current numerator `A` equal to the product of those groups increased individually by one. At least one remaining prime is at most `2k` or divides `A`. Otherwise the contribution of all remaining groups lies strictly between 1 and 2 and would have to be an integer. The available primes and exponents therefore fit into a finite tree. The proof bounds its size and shows every solution occurs in it. [Next-prime lemma](NightRankBranch.lean) · [Tree size](NightRankTree.lean) · [Coverage](NightRankCover.lean)
3. Let `N(K)` count solutions with `P(n) ≤ K`, including solutions larger than `K`. Set `F(j) = 10(2j+4)²+j`. The checked result gives `2^j N(K) ≤ 4√K` when `K ≥ 4^F(j)`. Hence `N(K) = O(√K exp(−c√log K))` for some `c > 0`. The proof combines the rank bound with the fact that a sufficiently large power of two in `n` forces `P(n)` to have the form `4^j a² b³`. [Count and interval bounds](NightRankDistribution.lean) · [Repeated-part split](NightRankTransfer.lean)
4. Group repeated parts into intervals between successive powers of four. Far enough out, the total weight in interval `t` is at most `200000000/t²`. The usual convergent sum of inverse squares therefore bounds the sum across intervals. Every unitary perfect number belongs to the interval selected by the base-four logarithm of its repeated part. This covers arbitrary finite subsums and gives convergence for the full set. The inequality `P(n) ≤ n` then gives the whole-number result. [Summability of interval weights](NightRankSeries.lean) · [Full sums](NightRankConvergence.lean)

## Replay

Build the earlier explicit count and bounded-rank transfer with the pinned Lean 4.33.1 toolchain. Keep the earlier imports on `LEAN_PATH`, then build these seven modules in order. [Explicit count setup](EffectiveCounting.md) · [Rank transfer setup](RankCounting.md)

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in NightRankBranch NightRankTree NightRankCover NightRankEnvelope NightRankDistribution NightRankSeries NightRankConvergence; do
  lean -j 1 -o "$module.olean" "$module.lean" || exit 1
done
```

The two final `Summable` declarations report only `propext`, `Classical.choice` and `Quot.sound`.
