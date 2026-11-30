# Counting by the repeated part using a published rank estimate

Let `P(n)` be the product of the full prime powers in `n` whose exponents are at least two. Let `N(K)` count all unitary perfect numbers `n` with `P(n) ≤ K`. We combine the project's repeated-part recovery with Tang and Yang's count of unitary perfect numbers at bounded prime rank. Two consequences are

- `N(K) = O(√K exp(−c√log K))` for an absolute `c > 0`.
- The sum of `1/√P(n)` over all unitary perfect numbers converges. So does the sum of `1/√n`.

The second statement allows the possibility of infinitely many examples. It says that the indicated positive weights still have a finite total. The counting transfer and the bound for an individual interval are formalized below with the published rank estimate as an explicit hypothesis. The summation and the application of Tang and Yang's theorem are given here on paper. [Counting transfer](NightRankTransfer.lean) · [Interval bound](NightRankShell.lean) · [Unconditional Lean counting estimate](EffectiveCounting.md)

## From rank to repeated parts

Write `r` for a bound on the number of distinct prime factors. For `r ≥ 3`, Theorem 2 of Tang and Yang, with multiplier 2, bounds the total number of unitary perfect integers of rank at most `r` by `2^((r+1)²)`. Indeed their stated bound is `(2^r+r−1)^(r−1) 2^(r−2)/(r−1)!`, and `2^r+r−1 ≤ 2^(r+1)`. This rank bound applies even when the size of the whole integer is unrestricted. Goto previously gave a stronger fixed-rank *size* bound than the elementary one in the four-module Lean proof. [Tang and Yang, Theorem 2, p. 191](https://ccj.pku.edu.cn/Article/DownLoad?id=180787080&type=ArticleFile) · [Goto, 2007](https://doi.org/10.1216/rmjm/1194275935)

For each nonnegative `j`, an example with fewer than `2j+2` copies of 2 has at most `2j+3` distinct prime factors. This follows from Subbarao and Warren's bound relating the number of odd components to the power of two. All the other examples have `P(n) = 4^j a² b³`, and the repeated part determines the whole number uniquely. Therefore

```
N(K) ≤ 2^((2j+4)²) + 3√K/2^j.
```

In particular `2^j N(K) ≤ 4√K` whenever `K ≥ 4^F(j)`, where `F(j) = (2j+4)²+j`. Choosing the largest admissible `j` gives `j` of order `√log K`, proving the first claim. [Formal split and cutoff](NightRankTransfer.lean) · [Subbarao and Warren, 1966](https://doi.org/10.4153/CMB-1966-018-4) · [Square-times-cube bound](NightFamilyGeometry.lean)

## A convergent sum

In the interval `4^t ≤ P(n) < 4^(t+1)`, each weight is at most `2^(−t)`. If `F(j) ≤ t < F(j+1)`, the number of examples is at most `4·2^(t+1)/2^j`. The total weight in that interval is consequently at most `8/2^j`. There are exactly `F(j+1)−F(j) = 8j+21` integer choices for `t` in that block. Summing the bounds for `j ≥ 0` gives at most `8 Σ (8j+21)/2^j = 464`. The interval result in Lean even includes the upper endpoint, so it also bounds each half-open interval used in this disjoint sum. [Checked interval bound](NightRankShell.lean)

The initial range has `P(n) < 4^16 = 4,294,967,296`. The project's checked repeated-part classification through ten quadrillion leaves only the five known numbers there, and each weight is at most 1. Thus the total sum is at most **469**. Finally, `1 ≤ P(n) ≤ n` gives the same upper bound for the whole-number weights. [Checked initial range](https://github.com/epowell40/open-math-agents/blob/252e86320ede8bd7d7a94d35d1b82c3f1424c836/research/erdos1052-prime-power-recovery/TenQuadrillion.md)

## Replay

Use the pinned Lean environment and the imports for the explicit counting bound. The conditional theorems take a finite cardinality inequality `RankBound` as an argument. [Environment and preceding modules](EffectiveCounting.md)

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j 1 -o NightRankTransfer.olean NightRankTransfer.lean &&
lean -j 1 -o NightRankShell.olean NightRankShell.lean
```
