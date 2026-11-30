# One input identifies a unitary perfect number

Factor a unitary perfect number and discard each prime that occurs just once. Multiply everything left, keeping **all** the copies of each repeated prime. The resulting single integer uniquely identifies the original number. The procedure `fromPowerfulPart` reverses this operation or returns `none` if no such number exists. Its correctness theorem covers every input. [Formal statement and examples](NightPowerfulPart.lean)

| Input | Original number |
| ---: | ---: |
| 1 | 6 |
| 4 | 60 |
| 9 | 90 |
| 64 | 87,360 |
| 163,840,000 | 146,361,946,186,458,562,560,000 |
| 36 | No solution |

For example, $90=2\cdot3^2\cdot5$. Removing 2 and 5 leaves 9. At the other extreme, the input in the fifth row is just $2^{18}\cdot5^4$. The procedure recovers ten additional prime factors. Each row is an exact Lean calculation. The five positive outputs are the five classical examples listed by the project.

Every unitary perfect number is even. Thus, if the supplied integer is odd, the original number had exactly one factor of two. The program restores that factor, computes the ratio needed from the missing odd primes, and recovers them from largest to smallest. It then checks the proposed original number and the input against each other. A single input can never produce two different answers. There is still no bound here on how large the input can be. [Why the ratio determines the missing primes](PrimeRecovery.md)

To replay, compile the four files in the earlier instructions, prepare the additional imported project reduction, then run `lean -o NightPowerfulPart.olean NightPowerfulPart.lean`. The imported project proof supplies the evenness theorem. [Project reduction and credits](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean)
