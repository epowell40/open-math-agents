# Two counts of the factor 2 force an odd prime to repeat

* If a unitary perfect number contains exactly sixteen copies of 2, then it also contains at least **two copies of 65,537**.
* If it contains exactly eighteen copies of 2, then it contains at least **two copies of 5 or two copies of 109**. The known 24-digit example has eighteen copies of 2 and four copies of 5.

Both statements apply however large the original number is. [Checked proof](NightSeedForcing.lean) · [Wall's factorization of the fifth example](https://doi.org/10.4153/CMB-1975-021-9)

For the first statement, the factor sum for the group of sixteen 2s is 65,537, a prime. It must divide the number. If it appeared just once, the contraction proved by @Rexarrior would give another unitary perfect number with fifteen copies of 2. The checked fifteen-copy exclusion rules this out. [Project contraction](https://github.com/lefttosolve2/open-math-agents/blob/87114239b2c3612d15a2d62a0e82ecb70e725756/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R3.lean) · [Fifteen-copy exclusion](NightBinaryResult.lean)

For the second statement, the corresponding factor sum is 262,145, or 5 × 13 × 37 × 109. If 109 occurs only once, its own factor sum is 110, which contributes another 5. The two separate contributions force two copies of 5 into the number. [Checked proof](NightSeedForcing.lean)

These observations narrow a search that retains just the repeated prime factors. Write their product as a fixed scale times a square times a cube. At exponent sixteen, the two sufficient scales are 65,536 multiplied by either the square or the cube of 65,537. At exponent eighteen, they are 262,144 multiplied by the square or cube of either 5 or 109. If the binary exponent is at least twenty and differs from twenty-one, the single scale 1,048,576 suffices. [Checked search formulas](NightScaledFamilies.lean)
