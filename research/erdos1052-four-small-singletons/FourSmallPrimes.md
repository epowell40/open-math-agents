# Four small possibilities for a single repeated odd prime

Write m for the number of times a unitary perfect number n can be halved before it becomes odd. Suppose four divides m and exactly one odd prime z repeats in the prime factorization of n. If z is greater than five and less than 4,485,296,422,913, only four values survive. Every row below is a necessary condition. Existence is open in each row. [Four-prime theorem](DayFourSmallSingletons.lean) · [Numerical cutoff at level 20](DayTwentyNamedCut.lean)

| Sole repeated odd prime z | Exact power of 2 dividing m | Lower bound for m | The number of copies of z is divisible by |
|---:|---:|---:|---:|
| 17 | 4 | 148 | 512 |
| 257 | 8 | 488 | 1,024 |
| 65,537 | 16 | 592 | 8,192 |
| 167,772,161 | 8,388,608 | 8,388,608 | 2,048 |

The exact power of two in the second column divides m with an odd quotient. Outside the first three rows, if z is greater than three, m is divisible by 1,048,576 and z is either 5, 167,772,161, or at least 4,485,296,422,913. In all these cases z occurs an even number of times. The last row uses the earlier level-23 multiplicity certificate. Its application to an arbitrary halving count is checked in the [fourth named case](DayAllFourNamed.lean). The cutoff itself is the next named surviving candidate in the level table. [Full alternatives](DayFourFinalOutcomes.lean) · [General divisibility alternative](DaySingletonAlternatives.lean) · [Prior level-23 argument](https://github.com/epowell40/open-math-agents/blob/476ebac0f2b6e6f46c069f0d121bc750422a7aef/research/erdos1052-fermat-repeated-primes/Level23Multiplicity.md)

## Ruling out the three starting counts

The individual prime-power components x of a unitary perfect number satisfy a product equation with factors (x+1)/x. Suppose the factors already chosen have product A/P. If k factors remain and the least remaining component is b, their equation gives (b+1)(2P−A) ≤ 2Pk. Each remaining factor is strictly greater than one, so 2P−A is a positive integer. Repeatedly taking the smallest component bounds every remaining prime power. Applied with just the power of two already chosen, every odd prime power in n is at most [2(m+1)2^m]^(2^m). This yields direct contradictions at m=4 and m=8 using the multiplicities in the first two rows. [Elementary product bound](DayDenominatorBound.lean) · [Application to an actual number](DayActualDenominators.lean)

At m=16, the simple prime three uses two factors of two in the product equation. After setting it aside, at most fifteen odd components remain. The same inequality finds three more components of size at most 750 each. The remaining components are then at most 2^108544. The required power of 65,537 exceeds 2^131072. This rules out m=16. [Checked calculation](DaySixteenDenominator.lean)

## Odd divisors of the halving count

At the respective levels 2, 3 and 4, the proof also excludes 49, 47 and 32 specified odd divisors of m. Each exclusion rules out all multiples of that divisor at its stated level. For example, if three divides m at level two, 241 divides the original number. Its successor 242 contains two copies of eleven, so seventeen cannot be the only repeating odd prime. The first odd multipliers left by these tests beyond one are 37, 61 and 37. Their products with 4, 8 and 16 give the first three lower bounds in the table. [Checked divisor lists and individual certificates](DayNamedOddDivisors.lean)

Some starting factors for these arguments appear in the Cunningham Project's November 15, 2026 main table, section 2+(4k), and in FactorDB. Credit for the tabulated factors belongs to the factoring contributors. The certificates independently verify primality and modular divisibility, as well as each subsequent link in the argument. The earlier unitary-product identity and bound on the number of odd prime factors are due to M. V. Subbarao and L. J. Warren, formalized for the project by @adammcarter. The small-prime argument also uses S. W. Graham's method and the project work credited in the earlier note. [Cunningham main tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/915) · [General singleton result and credits](https://github.com/epowell40/open-math-agents/blob/56d3412b382db3ee8278ee03a0d0abc88069631b/research/erdos1052-universal-singletons/UniversalSingletons.md)

The multiplicity certificates at bases 17 and 65,537 also use factors recorded in FactorDB for 17^256+1, 17^2048+1 and for 65,537 raised to 128, 256, 1024 and 2048, plus one. The catalogue supplies numerical starting points. The separate proof checks both their role as divisors and the consequences for the multiplicities. [Multiplicity certificates](DayNamedMultiplicities.lean) · [Factor references](NumericalSources.md)

## Replay

The complete dependency package contains 1,271 Lean sources and the replay script. All 1,272 files were unpacked and byte-compared to the local checked source package. In the pinned project environment with the parent reductions prepared, run `python3 unpack_sources.py --out checked` and then `lake env python3 /absolute/path/to/checked/replay_proof.py`. The script recompiles the local proof dependencies in a fresh directory. Erdős problem 1052 as a whole remains open. [Unpacker](unpack_sources.py)
