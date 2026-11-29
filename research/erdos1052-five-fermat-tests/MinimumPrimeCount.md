# A seven-copy example would require at least 29 different primes

Suppose n is unitary perfect and its only repeated odd prime is three, appearing exactly seven times. We prove that n would need at least **29 distinct prime factors**, including two. This conclusion passed the Lean kernel and uses none of the historical trial results or large numerical searches. [Prime-count theorem](DayTwentyNinePrimes.lean)

The known factors three, 5, 7, 11, 13, 19, 23, 31, 137 and 547, together with at least one of 37 and 43, give eleven fixed odd components after replacing three by its seventh power. Their total product is at most 477,828,824,702,994,765. At the same time, the power of two dividing n is at least two raised to the power 1,048,576.

If at most 26 primes divided n, fifteen or fewer components would remain after setting aside the eleven fixed ones. The product equation then bounds the size of each remaining component by a power of thirty times the fixed product. Thirty times that product is strictly below 2^64. The upper bound is therefore strictly below 2^(64 × 2^14), contradicting the required power of two. [Product bound](DayDenominatorBound.lean) · [Twenty-seven-prime proof](DayTwentySevenPrimes.lean) · [Known components and earlier credits](FiveFermatTests.md)

For the stronger result, suppose there are at most 28 primes. From the residual product equation the proof extracts three further components of size at most 340, 65,536 and 2^32. Two small tables bound the remaining numerical gap for either choice of companion prime. Fourteen or fewer components remain, and the power of two again exceeds their individual upper bound. [Twenty-nine-prime proof](DayTwentyNinePrimes.lean)

For context, Takeshi Goto proved a general whole-number bound in terms of the number of distinct prime factors. The argument here uses the eleven known odd components specific to this case. It reuses the unitary-product formula formalized by @adammcarter from the work of Subbarao and Warren. [Goto, 2007](https://doi.org/10.1216/rmjm/1194275935) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/915)

To reproduce, unpack the proof archive from this branch with `python3 unpack_sources.py --out checked`. Copy the new Lean sources linked above and `replay_prime_count.py` into the unpacked directory, then run `lake env python3 /absolute/path/to/checked/replay_prime_count.py` in the pinned project environment with its parent reductions prepared. [Replay entry point](replay_prime_count.py)
