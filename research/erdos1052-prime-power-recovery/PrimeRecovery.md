# Recovering a unitary perfect number from its repeated prime powers

Choose how many times two occurs, and specify every odd prime that occurs more than once together with its exponent. There is **at most one** unitary perfect number with those choices. A terminating procedure reconstructs the remaining primes if their required ratio is possible. Lean verifies both directions of the procedure's specification.

For example, start with six factors of two and no repeated odd primes. The fixed part is 64, whose unitary divisors sum to 65. The procedure receives 128/65, recovers the primes 13, 7, 5 and 3 in that order, and gives $64\cdot13\cdot7\cdot5\cdot3=87{,}360$. Starting with $2\cdot3^2$ gives the missing prime 5 and the number 90. Starting with $2^2\cdot3^2$ fails. All three computations have explicit kernel-checked examples. [Connection to unitary perfect numbers and examples](NightPerfectRecovery.lean)

## The recovery rule

For a finite set $S$ of odd primes, form the product of $(p+1)/p$ over $p$ in $S$. If $S$ is nonempty, its largest prime survives in the reduced denominator. Indeed, no $q+1$ in the numerator is divisible by this prime: $q+1$ is even, and its odd part is smaller than the largest prime. Conversely, every prime in the reduced denominator comes from $S$. The largest denominator prime therefore tells us the largest member of $S$. [Largest-factor and uniqueness proofs](NightSquarefreeRecovery.lean)

Remove the recovered factor $(p+1)/p$ from the ratio and repeat. The primes must strictly decrease. The procedure accepts when the remaining ratio reaches one. A repeated or even prime, or a nonunit ratio with denominator one, makes it reject. The specification proves that rejection rules out every finite set of distinct odd primes giving that ratio. [One-step proof](NightDecodeStep.lean) · [Executable decoder and correctness theorem](NightDecode.lean)

For the unitary perfect application, let $C$ be the product of the chosen prime powers, including the power of two. Let $U$ be the product of one plus each of those prime powers. The target ratio for the missing odd primes is $2C/U$. The function `completeTrial C U` reconstructs the candidate, checks its prime powers, and verifies the original unitary-divisor equation. The theorem `completeTrial_iff` proves that it returns a number exactly when that number is unitary perfect and has the specified two values. The general finiteness question still requires control over the infinitely many possible choices of fixed powers.

## Check the files

In the pinned Lean 4.33.1 project environment with the parent reduction prepared, copy these four sources to a scratch directory, add that directory to `LEAN_PATH`, and run:

```sh
for module in NightSquarefreeRecovery NightDecodeStep NightDecode NightPerfectRecovery; do
  lean -o "$module.olean" "$module.lean" || exit 1
done
```

All printed declarations in the original run used only `propext`, `Classical.choice`, and `Quot.sound`. The application uses the product formula formalized by @adammcarter from the work of M. V. Subbarao and L. J. Warren. S. W. Graham classified the examples with squarefree odd part. [Project reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean) · [Graham's paper](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)
