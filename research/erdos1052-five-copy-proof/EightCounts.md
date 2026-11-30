# Eight possible counts through 1,000

Suppose 3 is the only odd prime that occurs more than once in a unitary perfect number other than 90. If at most 1,000 copies of 3 occur, the only remaining counts are **11, 13, 19, 764, 877, 914, 953 and 983**. Both 811 and 827, and every odd multiple of either, are impossible. The eight remaining entries are necessary conditions. None gives a new unitary perfect number here. [Final theorem](NightCurveCounts.lean) · [Previous ten-count result and project credits](https://github.com/epowell40/open-math-agents/blob/0bced49881e9af22b9d9b8fbf4d07682cf8351a8/research/erdos1052-five-copy-proof/CountsThrough1000.md)

For 827 copies, one more than `3^827` has a particular 361-digit prime factor. That prime must occur in the candidate number. Adding one to it gives a multiple of both 5 and 19. Now 19 must occur too, and one more than 19 is also divisible by 5. The two separate occurrences force a repeated 5, contradicting the assumption. For 811 copies, a 365-digit prime supplies one occurrence of 5. A second comes by following the primes 1,753, 877 and 439. The project’s balance lemma makes this counting argument precise. Both large factors were found using FactorDB. [Divisibility proofs](NightCurveCounts.lean) · [FactorDB](https://factordb.com/)

## How the large primes were checked

PARI/GP 2.15.4 produced and verified two elliptic-curve primality certificates, with 51 and 50 steps respectively. The saved data below suffice to replay them without PARI or FactorDB. For each step, the generator supplies a curve, a point and modular inverses. Lean checks the arithmetic and proves that the number would have to be prime if its smaller auxiliary prime is prime. The two chains end at primes with ordinary Lucas proofs. [Compact certificate data](curve_rows.py) · [Replay program](replay_curve_counts.py) · [Terminal primes](CurveSmallPrimes.lean)

The arithmetic and finite-field interpretation adapt Kim Morrison’s Apache-licensed Hex ECPP sources to the project’s pinned Lean 4.33.1. Every auxiliary prime here is large enough for an elementary counting bound. Over residues modulo a prime `p`, each possible horizontal coordinate gives at most two vertical coordinates on a short elliptic curve. Counting its point at infinity gives at most `2p+1` points. Our proof encodes each finite point by its horizontal coordinate and one bit, and checks this bound in Lean. [Arithmetic](NightCurveArithmetic.lean) · [Reduction to a prime field](NightCurveReduction.lean) · [Point count and primality implication](NightCurveSound.lean) · [Original checker](https://github.com/leanprover/hex-ecpp/tree/c3127662195cab3c24c729c4bd5f0e8324835c79) · [Original soundness proof](https://github.com/leanprover/hex-ecpp-theory/tree/2911ff9bb39ce993181c03d4c035279744d700bf) · [License](HexSoftwareLicense.md)

## Replay

First complete the linked ten-count proof in its pinned environment, retaining its build and all its dependencies on `LEAN_PATH`. Set `PACKAGE` to this directory and `NEW_BUILD` to an empty output directory, then run the following command. Python 3.8 or later is needed for modular inversion. The generator uses the standard library.

```sh
python3 "$PACKAGE/replay_curve_counts.py" --work "$NEW_BUILD"
```

Lean checks the four support modules, all 101 certificate steps and the final number-theoretic result. The final declarations `OMA.CurveCounts.avoid_two_families` and `OMA.CurveCounts.eight_counts` report only `propext`, `Classical.choice` and `Quot.sound`. The full finiteness question and the remaining eight cases stay open in this work.
