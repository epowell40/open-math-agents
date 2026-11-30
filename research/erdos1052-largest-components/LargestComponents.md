# Where to look for the smallest new unitary perfect number

Write a number as a product of primes, then group together all copies of the same prime. For 90, the groups are 2, 9 and 5. The largest group, 9, uses two copies of 3. **If a sixth unitary perfect number exists, the smallest new one must also have a largest group that uses at least two copies of its prime.** [Checked smallest-example theorem](NightLargestExamples.lean)

There is a second conclusion for new examples of any rank. If the largest group consists of a single prime, then the number has **more than 600,000 decimal digits**. Its largest group is a Fermat prime of the form $2^{2^t}+1$ for some $t\ge20$. The proof uses explicit proper divisors to exclude levels 5 through 19. The indices that survive this particular check are necessary conditions. [Checked size theorem](NightLargestNewFermat.lean) · [Divisibility checks](NightLargestFermat.lean) · [FermatSearch factors and discoverer credits](https://www.fermatsearch.org/factors/faclist.php)

## The reduction

Let $n$ be unitary perfect and $a$ the exponent of 2 in $n$. Suppose its largest prime-power component consists of a single prime $p$, and $a\ge2$. The unitary divisor formula gives $2n=\prod_q(1+q^{v_q(n)})$. The prime $p$ divides one of the factors on the right. That factor is at most $p+1$, so it must equal $p$. Its predecessor $p-1$ is an even prime power, which forces $p=2^a+1$.

An earlier project lemma removes that prime and one copy of 2. The resulting number $m=n/(2p)$ is again unitary perfect. When $a\ge3$, primality of $2^a+1$ forces $a$ to be even. The exponent of 2 in $m$ is consequently odd and greater than one. Applying the same argument to $m$ shows that its largest component must use a repeated prime. The original $n$ can be recovered by multiplying $m$ by $2(2^{v_2(m)+1}+1)$. [Contraction by @Rexarrior](https://github.com/lefttosolve2/open-math-agents/blob/87114239b2c3612d15a2d62a0e82ecb70e725756/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R3.lean) · [Checked one-step reduction](NightLargestComponent.lean)

Except for 6 and 60, every unitary perfect number either has a repeated largest component itself or is obtained in one step from one that does. In particular, the entire set is finite if and only if the subset with a repeated largest component is finite. For a new example, the smaller predecessor in this argument is also new. Of the five known numbers, only 6 and 90 have an odd exponent of 2. In both, that exponent is 1. This rules them out as the predecessor, whose exponent is odd and greater than one. [Coverage and smallest-example proof](NightLargestExamples.lean) · [Finiteness equivalence](NightLargestComponent.lean)

For the size bound, the checked small-exponent classification excludes $a\le11$ for new examples. If $a=16$, the smaller number would have exactly 15 copies of 2, a case already ruled out. A prime of the form $2^a+1$ forces $a=2^t$. The verified divisors then give $t\ge20$. Since $2^a$ and $2^a+1$ are relatively prime and both divide $n$, their product gives the stated decimal bound. [Small powers of two](NightBinaryResult.lean) · [Final theorem](NightLargestNewFermat.lean)

The four project imports include work credited to @adammcarter and @ubuwaits. See also the classical papers by Subbarao and Warren and by Wall for the divisor formula, small cases and the five known examples. [Project small-exponent classification](https://github.com/lefttosolve2/open-math-agents/blob/87114239b2c3612d15a2d62a0e82ecb70e725756/reductions/Erdos1052.erdos_1052.R2.lean) · [Subbarao and Warren, 1966](https://doi.org/10.4153/CMB-1966-018-4) · [Wall, 1975](https://doi.org/10.4153/CMB-1975-021-9)

## Replay

Use the project's pinned Lean 4.33.1 environment, with the original problem module already built. Download this entire research directory. From the pinned Lake environment, run the following command with absolute paths. The replay checks the Git fingerprints of four official sources, builds thirteen research modules, and checks the printed axiom dependencies of the named results. [Pinned environment setup](https://github.com/epowell40/open-math-agents/blob/f12f31d10905b8121707d817f6198c9aa163e495/research/erdos1052-seven-factor-proof/PrepareProject.md) · [Replay script](replay_largest.py)

    python3 "$PACKAGE/replay_largest.py" --project "$PROJECT_CHECKOUT" --work "$EMPTY_BUILD_DIRECTORY"
