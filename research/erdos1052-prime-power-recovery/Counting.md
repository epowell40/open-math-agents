# Counting unitary perfect numbers from their repeated prime factors

Let $K$ be any nonnegative integer. There are at most $3\sqrt{K}$ unitary perfect numbers whose repeated prime powers multiply to at most $K$, **regardless of the size of the original numbers**. In particular, at most $3\sqrt{X}$ unitary perfect numbers are at most $X$. Dividing by $X$ shows that their proportion among the positive integers tends to zero. [Checked counting theorem](NightProfileDensity.lean)

For example, there are at most three million unitary perfect numbers whose repeated prime powers multiply to at most one trillion. The five known examples are among them. The separate exact calculation for smaller inputs gives a much sharper conclusion in its range. [Exact calculation through 200 million](TwoHundredMillion.md)

## Proof

Subbarao previously proved that unitary perfect numbers have density zero. Hagis and Lord credited him in their study of unitary harmonic numbers, where they also counted by separating the powerful and squarefree parts. Here the formal bound counts solutions by the size of the repeated part alone. [Hagis and Lord, proof of Theorem 3 and following remark](https://doi.org/10.2307/2039834) · [Guy and Klee, p. 1117](https://doi.org/10.2307/2316321)

Keep all copies of each prime that repeats and discard primes that occur only once. The resulting product uniquely determines a unitary perfect number. Every such product has the form $a^2b^3$ with positive integers $a,b$. Consequently the number of possible answers is at most the number of pairs with $a^2b^3\le K$. Counting more than one representation of a product only increases this upper bound. [Recovery proof](OneNumber.md) · [Square-times-cube lemma](NightPowerfulRange.lean) · [Golomb on powerful numbers](https://doi.org/10.1080/00029890.1970.11992598)

For fixed $b$, there are at most $\sqrt{K}/(b\sqrt b)$ choices of $a$. The $b=1$ term is at most $\sqrt K$. For $b\ge2$, the factor $1/(b\sqrt b)$ is at most $2(1/\sqrt{b-1}-1/\sqrt b)$. Adding these differences cancels the intermediate terms, contributing at most another $2\sqrt K$. Lean checks the finite sum, including $K=0$. [Exact finite enumeration](NightProfileCounting.lean) · [Square-root estimate](NightProfileDensity.lean)

This also gives an equivalent formulation of the original question. There are finitely many unitary perfect numbers if and only if their repeated-prime products have a common upper bound. One direction takes the largest product in a finite list. In the other direction, each product below the bound gives at most one solution. Finding such a bound for all solutions remains open. [Equivalence with the original conjecture](NightProfileCounting.lean)

The files compile in the project's pinned Lean 4.33.1 environment. Build the earlier recovery modules through NightPowerfulRange, followed by NightProfileCounting and NightProfileDensity. The finiteness equivalence and the two square-root bounds use only propext, Classical.choice, and Quot.sound. [Earlier build instructions](Million.md)
