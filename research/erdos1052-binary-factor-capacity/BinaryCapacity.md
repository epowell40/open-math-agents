# How large must a prime factor of the binary component be?

Suppose a positive integer equals half the sum of its unitary divisors. A divisor is unitary when it shares no prime factor with its complementary divisor. Write the integer as a power of two times an odd number, and let (m) be the exponent of two. This note bounds the part of (2^m+1) that can be made from small primes. It applies to every unitary perfect number in the Erdős #1052 formalization.

For example, 87,360 factors as (2^6\cdot3\cdot5\cdot7\cdot13). Its odd primes all occur once. At the cutoff eight, the theorem forces a prime greater than eight in (2^6+1). Here (65=5\cdot13), so that prime is 13.

## Statement

Choose an integer (b\ge 0). Write (\pi(b)) for the number of primes at most (b). Let (A) be the sum of the **full exponents** of the odd primes at most (2^b) that occur at least twice in the original number. If (d\mid 2^m+1), then at most (\pi(b)+A) prime factors of (d), counted with multiplicity, are at most (2^b). In particular:

- If every prime dividing (d) is at most (2^b), then (d\le 2^{b(\pi(b)+A)}).
- If (b(\pi(b)+A)\le m), at least one prime dividing both the original number and (2^m+1) exceeds (2^b).

## Why it works

For every odd prime (p\le 2^b) occurring exactly once, the divisor-sum formula supplies a factor (p+1). Unless (p+1) is a power of two, it consumes at least one odd prime factor at most (2^b). When (p+1=2^e), primality of (p) forces (e) to be prime, and (e\le b). At most (\pi(b)) of the primes (p) have this exception. Counting the odd prime factors available on the two sides of the divisor-sum identity gives the stated bound.

## Rechecking

Use the project's pinned Lean 4.33.1 environment, with the reduction imports prepared. Copy the four Lean sources from this directory into a scratch directory, add that directory to `LEAN_PATH`, and run:

```sh
for module in DayFermatCheck DayFermatPaths NightUniversalCapacity NightSquarefreeCapacity; do
  lean -o "$module.olean" "$module.lean" || exit 1
done
```

The last two files print the axiom dependencies of the four main declarations. The original run reported only `propext`, `Classical.choice`, and `Quot.sound`. This is a reusable research lemma. The project’s original finiteness question remains open.

The starting product identity is the project's formal reduction of the Subbarao–Warren unitary-divisor formula. [Project reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean) · [Project verification instructions](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)
