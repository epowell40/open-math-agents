# Counting by the repeated part gives a vanishing square-root ratio

Write `N(K)` for the number of unitary perfect numbers whose repeated prime factors, with their full multiplicities, multiply to at most `K`. For example, the repeated part of 90 is 9. We prove **`N(K)/√K → 0`**. The count includes numbers whose whole size exceeds `K`. Counting by the size of the whole number satisfies the same limit. [Lean statements](NightSparseCount.lean)

This strengthens our earlier fixed-coefficient bound. For every positive fraction, however small, the count eventually falls below that fraction times `√K`. The argument gives a rarity statement and leaves open whether the complete list is finite. [Previous explicit bound for all cutoffs](https://github.com/epowell40/open-math-agents/blob/902817f9abe75b6893e21dbdbf6cd5cbf04a28df/research/erdos1052-prime-power-recovery/CountingFamilies.md)

## Proof

1. Fix a nonnegative integer `j`. Only finitely many unitary perfect numbers contain fewer than `2j+2` copies of 2. Subbarao and Warren showed that a fixed number of distinct prime factors gives only finitely many examples. The number of distinct prime factors is at most two more than the number of copies of 2. Let `C(j)` count this finite set. [Subbarao and Warren, Theorem 4 and Lemma 1](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/unitary-perfect-numbers/741FD190AF22FFAC67645BCB29324531) · [Existing project formalization](https://github.com/lefttosolve2/open-math-agents/blob/7dfd818adf1bc330874c079405da805255d2db95/reductions/Erdos1052.erdos_1052.R1.lean)
2. For every other example, remove `4^j` from the repeated part. The result is a square times a cube. Every prime exponent that remains is zero or at least two, and each such exponent is twice a nonnegative integer plus three times a nonnegative integer. [Checked decomposition](NightSparseScale.lean)
3. Each repeated part identifies at most one solution. The earlier square-times-cube count therefore gives `N(K) ≤ C(j) + 3√K/2^j`. Choose `j` large enough to make the coefficient as small as desired. For this fixed `j`, dividing the finite constant by `√K` makes its contribution tend to zero. [Finite inequality and limits](NightSparseCount.lean) · [Square-times-cube estimate](NightFamilyGeometry.lean)

## Replay

Use the pinned Lean 4.33.1 environment and the compiled imports from the earlier family count. These two modules add no new external dependency. [Earlier sources and dependencies](https://github.com/epowell40/open-math-agents/blob/902817f9abe75b6893e21dbdbf6cd5cbf04a28df/research/erdos1052-prime-power-recovery/CountingFamilies.md)

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j 1 -o NightSparseScale.olean NightSparseScale.lean &&
lean -j 1 -o NightSparseCount.olean NightSparseCount.lean
```

The proof checker reports only `propext`, `Classical.choice` and `Quot.sound` for the two limits and the intermediate counting inequality.
