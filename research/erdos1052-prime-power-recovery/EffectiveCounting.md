# An explicit upper bound on the number of unitary perfect numbers

Let `N(K)` count unitary perfect numbers whose repeated prime factors, with all their copies, have product at most `K`. For 90 that product is 9. The whole number can exceed `K`. This proof gives an explicit upper bound at every cutoff. It also bounds the number of whole unitary perfect numbers up to `K`. [Final statements](NightIteratedCount.lean)

Write `L(t)` for the floor of the base-two logarithm, with `L(0) = 0`, and put `w(K) = 1 + L(4 L(L(K)) + 10)`. For every nonnegative integer `K` we prove

```
N(K)² L(K) ≤ 2048 K w(K).
```

In particular, as `K` tends to infinity the count is `O(√(K log log log K / log K))`. This makes the rate explicit in the earlier result `N(K)/√K → 0`. Whether the entire list is finite remains open. [Earlier proof and dependencies](https://github.com/epowell40/open-math-agents/blob/378c6a8575ad9f874f7582962fbe3ab34b93212b/research/erdos1052-prime-power-recovery/SparseCount.md)

## Argument

1. If a unitary perfect number has at most `k` distinct prime factors with `k > 0`, its size is at most `(2k)^(2^k)`. Group each prime with all its copies. Once the product `B` of the smallest groups is known, the next smallest group is at most `2kB`. The proof uses the unitary divisor sum identity and the fact that a positive integer difference is at least one. This gives an explicit version of fixed-factor-count finiteness. [Size bound](NightEffectiveSize.lean) · [Subbarao and Warren, Theorem 4](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/unitary-perfect-numbers/741FD190AF22FFAC67645BCB29324531)
2. Put `M(j) = (4j+6)^(2^(2j+3))`. The cases with fewer than `2j+2` copies of 2 have whole size at most `M(j)`. The earlier square-times-cube count covers all remaining cases. Thus `N(K) ≤ M(j) + 3√K/2^j`. Once `K ≥ (2^j M(j))²`, we have `2^j N(K) ≤ 4√K`. [Effective cutoff](NightEffectiveCount.lean)
3. The cutoff above is at most 2 raised to `32·4^j·(1 + L(4j+6))`. Choose the last scale below `L(K)` and bound the gap to the next scale. The small cutoffs use `N(K) ≤ 3√K`. The argument also gives an alternative bound with a single logarithm. [Scale comparison and final bound](NightIteratedCount.lean) · [Single-logarithm bound](NightLogCount.lean)

## Replay

First build the earlier sparse count in the pinned Lean 4.33.1 environment and keep those imports on `LEAN_PATH`. From this directory, run the four modules in order. [Earlier replay instructions](https://github.com/epowell40/open-math-agents/blob/378c6a8575ad9f874f7582962fbe3ab34b93212b/research/erdos1052-prime-power-recovery/SparseCount.md)

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in NightEffectiveSize NightEffectiveCount NightLogCount NightIteratedCount; do
  lean -j 1 -o "$module.olean" "$module.lean" || exit 1
done
```

Both final declarations report only `propext`, `Classical.choice` and `Quot.sound`.
