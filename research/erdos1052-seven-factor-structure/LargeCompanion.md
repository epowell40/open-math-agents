# A large second prime in each of the five Fermat cases

If a unitary perfect number has 3 as its only repeated odd prime, appearing exactly seven times, one of its prime factors must have at least **804 decimal digits**. In four of the five remaining cases the minimum is much higher. This bound concerns a second prime factor of the same Fermat number as the small distinguished factor. [Full theorem](NightActualLarge.lean)

| Fermat index t | Proved lower bound for the second prime q | Minimum decimal digits |
| --- | ---: | ---: |
| 20 | q > 2^2668 | 804 |
| 24 | q > 2^11806 | 3,554 |
| 33 | q > 2^315423 | 94,952 |
| 34 | q > 2^452856 | 136,324 |
| 35 | q > 2^650182 | 195,725 |

The smaller distinguished factor z satisfies 2^(t+21) < z ≤ 2^69 and is 2 modulo 3. The large companion q is 1 modulo 3. Both divide the Fermat number 2^(2^t)+1 and the proposed unitary perfect number. The five indices and the bounds on z come from the earlier checked reduction. [Five-factor source package](https://github.com/epowell40/open-math-agents/blob/32297cef91855925aabd1b0084a07bc58b9ec32d/research/erdos1052-five-fermat-tests/FiveFermatTests.md)

## Counting small factors

Fix a bound 2^b. Each shifted prime p+1 with p ≤ 2^b either uses a factor of 3, is a pure power of 2, or has a smaller prime divisor above 3. At most seven shifted primes can use a factor of 3. If p+1 is a power of 2, its exponent is prime and at most b. In the last case, choose one smaller divisor. The balance equation makes these chosen divisors distinct. A divisor of the binary component cannot also be chosen, since a second occurrence would force its square to divide the original number. Cancelling the two finite counts gives an upper bound of π(b)+7 on the number of eligible small terminal primes. Here π(b) counts the primes up to b. [Counting lemma](NightTerminalCount.lean)

The Fermat number at the exact binary level is squarefree in this family. If every one of its prime factors were at most 2^b, their product would be at most 2^(b(π(b)+7)). For each row in the table the exponent on the right is at most 2^t, whereas the Fermat number itself is 2^(2^t)+1. This forces a larger factor. [Product argument](NightLargeFactor.lean)

The prime counts are upper certificates. Every integer excluded from a count has a proper divisor checked with integer arithmetic or is below two. All five bounds were replayed in Lean's kernel. The full theorem uses only propext, Classical.choice and Quot.sound. To replay, unpack the earlier five-case source package, place the Lean files from this directory alongside those sources and compile the imports of NightActualLarge.lean in the project's pinned environment. The arithmetic behind the count is in NightCountBlocks.lean and the individually checked NightCount files. [Arithmetic checker](NightCountBlocks.lean) · [Largest count](NightCountTo650182.lean)

The underlying balance and product reduction build on work by @nocluetoday and the project's earlier contributors. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/50413)
