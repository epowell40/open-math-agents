# Five forced primes in the odd residual branch

In the branch of Erdős #1052 where 5, 7 and 11 have already been removed and 17, 47 and 61 are absent, the remaining set $R$ must contain **13, 19, 31, 37 and 43**. This applies directly to all four children in @PastaPastaPasta's split. It requires the residual balance equation and oddness. The lower bound on the exponent follows from the earlier finite sieve. [Checked theorem](DayResidualProfile.lean) · [Four children](https://github.com/lefttosolve2/open-math-agents/pull/91619)

Remove these five primes and call the new set $T$. Write $w$ for the number of factors of 2 in the product of $p+1$ over $T$. The original exponent is now $w+24$. Removing the five primes preserves the number of factors of 3 in that product. In the project's branch this number is two. The exact equation becomes

$$
(2^{w+24}+1)\prod_{p\in T}(p+1)=2^w\cdot17{,}311{,}671\prod_{p\in T}p.
$$

The new constant is $27\cdot13\cdot31\cdot37\cdot43$. For every $p\in T$, **none of 5, 7, 11, 17, 19, 23, 47, 61, 137 or 547 divides $p+1$**. These exclusions can be used when enumerating each of the four children. Their remaining bounds are open in this proof. [Checked equation and exclusions](DayResidualPeel.lean)

The proof restores the six fixed primes in @Raimo33's residual equation, uses @nocluetoday's original product formulation and the previously checked finite sieve, and then applies the new six-factor profile. @PastaPastaPasta organized this branch into the four children, drawing on @Saevarl's earlier search. [Earlier profile and credits](DayLocalProfile.md) · [Residual branch and search credits](https://github.com/lefttosolve2/open-math-agents/blob/11a1bb9d58126559930e82e0c7b1d861f6f3a26c/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean)

For replay, make DayLocalProfile and ExtendedSevenBases available in the pinned project environment. Compile DayResidualProfile and then DayResidualPeel. Both files print the axioms of their conclusions for inspection. [Finite sieve and credits](https://github.com/epowell40/open-math-agents/blob/b105930129266c31ac8897eb74102fbe5fc1c2ee/research/erdos1052-seven-factor-seeds/ExtendedSevenBases.lean)
