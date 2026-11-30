# What can multiplying by two primes reach?

Start with any of the five known unitary perfect numbers. Multiply or divide by two primes, keeping the result only when it is again a unitary perfect number. **The only moves are between 6 and 60, and between 6 and 90.** The multipliers are $2\cdot5$ and $3\cdot5$. Even a long sequence of such moves cannot lead from the five known examples to a new one. [Known neighbors](NightPrimePairNeighbors.lean) · [Both moves and closure under all finite walks](NightPrimePairExamples.lean)

The same rule limits what could happen among undiscovered examples. Starting from **any** example, at most two successive upward moves are possible. Even with division allowed between multiplications, the entire connected group has at most **four** distinct numbers, including the starting point. The bound leaves open whether an undiscovered group with four members exists. [Upward chains](NightPrimePairChains.lean) · [Four-member bound](NightPrimePairComponent.lean)

## Which two primes work?

Suppose $m$ is unitary perfect and $r,q$ are primes, initially allowing $r=q$. The number $rqm$ is unitary perfect exactly when, after exchanging the names of the primes if needed, $r$ divides $m$, $q$ does not divide $m$, and

$$
(r-1)q=1+r^{e+1},\qquad e=v_r(m).
$$

Here $e$ counts the copies of $r$ in $m$. A prime already present causes the unitary-divisor sum to grow by less than the multiplier. An entirely new prime causes it to grow by more. Balancing one of each gives the displayed equation. Since $r$ leaves remainder one upon division by $r-1$, the equation forces $r-1$ to divide 2. Thus $r$ is either 2 or 3. The other prime is at least 5. [Changes in the divisor sum](NightPrimePairSteps.lean) · [Necessary and sufficient condition](NightPrimePairRule.lean)

The exponent $e$ must be odd. Otherwise $e+1$ is odd. For $r=2$, this would make the new prime $2^{e+1}+1$ divisible by 3. For $r=3$, it would make $3^{e+1}+1$ divisible by 4 and the new prime even. Each upward move therefore uses up one odd exponent among 2 and 3 while leaving the other exponent unchanged. [Parity proof](NightPrimePairChains.lean)

For the four-member bound, the two exponents each have only two possible positions along any walk. A move changes an odd exponent to the next even one, or reverses that same change. The equation fixes the multiplier for each such pair of positions. Multiplying the current number by the multipliers for all its odd positions gives a quantity preserved by every move. Two numbers reached from the same starting point with the same two positions must consequently be equal. [Invariant and counting proof](NightPrimePairComponent.lean)

Every perfect number can be traced down to one that cannot be divided by any pair of primes while remaining perfect. Every such starting point can reach at most four numbers even if all directions are allowed. Therefore the whole set is finite if and only if there are finitely many of these starting points. Every undiscovered example would belong to a group containing an undiscovered starting point. [Reduction of the finiteness question](NightPrimePairRoots.lean)

## A consequence for the smallest new example

If the smallest new example has exactly two copies of 3, it must also contain at least two copies of 5. If it has exactly four copies of 3, it must contain at least two copies of 41. In either case, a single copy of the indicated prime would allow division by a pair of primes to make a smaller unitary perfect number. The known-neighbor theorem rules out arriving from any of the five known examples this way. [General contraction](NightPrimePairContraction.lean) · [The two concrete cases](NightPrimePairExamples.lean)

The inputs include the classical unitary-divisor product formula of Subbarao and Warren and the existing project proofs of the formula and evenness. The project already has a contraction for $r=2$ by @Rexarrior. The two-prime rule above covers both allowable repeated primes and steps in either direction. [Subbarao and Warren, 1966](https://doi.org/10.4153/CMB-1966-018-4) · [Earlier contraction and source credit](https://github.com/epowell40/open-math-agents/blob/238f1363bd6f4c2d342e9235de58a73ec7d4dabe/research/erdos1052-largest-components/NightFermatContraction.lean)

## Replay

Use the project's pinned Lean 4.33.1 environment with its original problem module built. Download this research directory and run the command below from that environment using absolute paths. The script checks three official source fingerprints, builds thirteen research modules and audits the named theorems for unapproved assumptions. [Environment setup](https://github.com/epowell40/open-math-agents/blob/f12f31d10905b8121707d817f6198c9aa163e495/research/erdos1052-seven-factor-proof/PrepareProject.md) · [Replay script](replay_prime_pair.py)

    python3 "$PACKAGE/replay_prime_pair.py" --project "$PROJECT_CHECKOUT" --work "$EMPTY_BUILD_DIRECTORY"
