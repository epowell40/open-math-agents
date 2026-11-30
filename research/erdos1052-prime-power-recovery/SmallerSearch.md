# Removing 4,096 before the square-times-cube search

Keep all copies of every repeated prime in a unitary perfect number and multiply them to get an integer K. Every example outside the five known ones would have K equal to 4,096 times a square times a cube. The square and cube can each be 1. This removes most of the inputs to the earlier search. [Proof of the new input form](NightScaledShape.lean) · [Earlier recovery method and examples](OneNumber.md)

The small-exponent classification excludes a new example with at most eleven copies of 2 or with exactly thirteen. After removing twelve copies of 2 from K, the remaining exponent of 2 is either zero or at least two. All the odd primes in K already occur at least twice. Each remaining exponent can therefore be written as a multiple of two plus a multiple of three. [Small-exponent classification used here](NightBinaryResult.lean) · [Related earlier project result by @ChristFollower873461](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R3.H1.lean)

For any cutoff X, the number of unitary perfect numbers whose repeated part is at most X is at most **5 + 3√⌊X/4096⌋**. The same upper bound holds for the number of whole unitary perfect numbers up to X. The first version counts even those numbers whose whole size exceeds X. The factor of 64 improvement in the square-root term comes from removing 4,096 before counting the inputs. This is an explicit bound within an older area of research on density. [Counting proof](NightCompressedCounting.lean) · [Final inequalities](NightCompressedDensity.lean) · [Previous estimate and historical references](Counting.md)

## Bounding the size of the whole number

The same recovery argument gives size information before reconstructing a candidate. Let C be K if K is even, and 2K otherwise. Write a for the number of copies of 2 in C. Every odd prime that occurs just once in the whole number is at most C + 1. There are at most a + 1 such primes, so the whole number is at most **C(C + 1)^(a + 1)**. The proof also gives the exact largest single odd prime whenever one exists, using only C and its unitary divisor sum. [Formal size bounds](NightProfileSize.lean) · [Project bound on the number of odd factors](https://github.com/lefttosolve2/open-math-agents/blob/87114239b2c3612d15a2d62a0e82ecb70e725756/reductions/Erdos1052.erdos_1052.R1.lean)

For example, 90 has K = 9 and C = 18. Double C to get 36. The unitary divisors of 18 sum to 30. Reducing 36/30 gives 6/5, so 5 is the largest odd prime appearing just once in 90. In general it is the largest prime in the reduced denominator. [Proof that the largest prime survives in the denominator](NightSquarefreeRecovery.lean)

Lean 4.33.1 checked the input form, the counting arguments and the size bounds using the project's ordinary assumptions. The results are consequences of the cited earlier work and our preceding recovery and small-exponent proofs.
