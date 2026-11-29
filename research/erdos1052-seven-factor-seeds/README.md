# The exact power-of-two seed condition at exponent 69

This calculation concerns one product inequality in Erdős problem 1052. The original reduction asks for an estimate at exponent 256 and singles out a prime divisor of a Fermat number. The calculation below gives an estimate at 69 using only two remainders of the distinguished prime. [Original reduction by @nocluetoday](https://github.com/lefttosolve2/open-math-agents/pull/50413)

Let $P$ be a finite set of primes greater than three containing $5,7,23,137,547$. Write $A=2188\prod_{p\in P}(p+1)$ and $B=4374\prod_{p\in P}p$. Assume $A<B$ and that for some integer $b\ge 0$,

$$
\prod_{p\in P}(p+1)\mid 2^b3^7\prod_{p\in P\setminus\{547\}}p.
$$

Suppose some $q\in P$ is 2 modulo 3 and 1 modulo $2^s$, with $s\ge1$. The reproducible finite calculation gives $(2^{69}+1)A<2^{69}B$ for every such set when $s=5$. A stronger congruence implies the same one modulo 32. At $s=4$ a set of 36 primes violates the inequality. Its distinguished prime is 17. The same example works for every smaller positive $s$. Thus **5 is the least exponent for the seed modulus** under these hypotheses.

## Reproduce the upper bound

Put both Python files in one directory and run the following command with Python 3.

```sh
python check_fermat_seed_gap.py --residue-bits 5
```

The search visits 14,338,219 prefixes to a maximum depth of 50. It encounters 37,042 first qualifying prime choices. Two independent runs of the search loop gave the same counts for the prefixes and first choices. The proof of coverage is in the two file headers. A factor of three must remain available until the first qualifying prime enters the set. Only exact integer comparisons and verifiable compositeness tests eliminate candidates. [Seven-factor search](check_fermat_seed_gap.py) and [coverage bound and primality filters](check_six_unit_gap.py)

## Checked Lean results

The pinned Lean kernel verified the modulus-16 counterexample, including every primality, product and divisibility claim. The power of two used in its divisibility certificate is 350. [Counterexample](SeedPassExample.lean)

The companion proof shows why this seed condition applies to the original unitary perfect number equation whenever the exponent of two is divisible by eight. Taking the modulus-32 gap as a hypothesis, that exponent must then be below 69. Lean verified the implication and the existence of the required prime. The upper bound itself is currently supported by the exhaustive Python calculation above. [Application to the original equation](SeedPassResidue.lean)
