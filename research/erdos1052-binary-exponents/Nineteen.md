# No unitary perfect number can be halved exactly nineteen times

For every unitary perfect number, the exponent of two differs from 19. This holds without any bound on the original number or any restriction on repeated odd primes. The complete proof fits in one Lean source file. [Standalone proof](BinaryNineteenStandalone.lean)

The search removes odd prime powers from smallest to largest. After each choice, some prime factors in the reduced denominator of the remaining ratio are compulsory. Two different compulsory primes require two different remaining prime powers. This lets the proof bound the contribution of those factors individually and use the available count only for the others. Every proposed cutoff is checked against that inequality with exact arithmetic.

The program that proposed the cutoffs visited 1,653 states, examined 3,653 odd candidates and supplied 802 cutoffs. The standalone file contains all its proposals and independently verifies the conclusion. Lean 4.33.1 reported only `propext`, `Classical.choice`, and `Quot.sound` for `OMA.BinaryDemand.no_nineteen`. To reproduce, run `lean BinaryNineteenStandalone.lean` in the pinned environment with the specified project reduction prepared.

The argument continues the prime-power enumeration used in this project and in the earlier literature. The project’s checked proof through exponent 13 also uses compulsory denominator primes. A separate proof covers 15 and 17. [Earlier project proof through 13](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R3.H1.lean) · [Fifteen and seventeen](FifteenAndSeventeen.md) · [Wall's paper](https://doi.org/10.4153/CMB-1975-021-9)
