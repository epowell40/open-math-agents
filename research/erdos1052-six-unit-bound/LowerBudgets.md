# The product gap with fewer factors of three

The shared gap problem in Erdős #1052 allows six factors of three in the product of the shifted primes. Keeping the original product, the same five fixed primes, and the exclusion of 547 as a supplier, we also tested what happens when that allowance is smaller. The exponent in this table measures how close the product can come to its upper bound. A larger exponent asks for a smaller gap. [Original six-factor statement](https://github.com/lefttosolve2/open-math-agents/pull/50413)

| Factors of three allowed | Last exponent with a counterexample | First exponent passing the exhaustive integer check | Prefixes checked |
|---|---:|---:|---:|
| 3 | 3 | 4 | 36 |
| 4 | 42 | 43 | 7,406 |
| 5 | 50 | 51 | 146,418 |

Lean verifies each of the three counterexamples, including primality of every member of the displayed sets. Lean also verifies the entire upper bound for the three-factor case, giving the exact threshold 4. The Python replay covers all three upper bounds with integer arithmetic. [Three counterexamples](LowBudgetExamples.lean) · [Three-factor upper bound](ThreeFactorSharp.lean) · [Exhaustive calculation](check_lower_budgets.py)

These statements concern the abstract product gap. The primes in a counterexample satisfy its divisibility and product conditions. Establishing that an actual unitary perfect number exists would require the original exact equality.
