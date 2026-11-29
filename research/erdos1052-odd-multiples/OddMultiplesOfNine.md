# Odd multiples of nine in the seven-factor case of Erdős #1052

Suppose a unitary perfect number has exactly one repeated odd prime, namely 3, and its exponent is seven. Count the factors of 2 in that number. The count cannot be nine times an odd number. For example, this excludes 11,331 and 12,897, the odd multiples of nine obtained from 1,259 and 1,433. The two smaller counts themselves remain open in this argument. [Combined theorem](DayNineFinal.lean)

If the count is nine times an odd number, then 2 raised to that count, plus 1, is divisible by 513 and therefore by 27. Cancelling those three factors of 3 from the known balance equation leaves an allowance of four. The resulting product would have to be closer to its upper limit than the four-factor inequality permits. The finite proof already available for counts below 256 takes care of the small values. [Cancellation and implication](DayNine.lean) · [Earlier finite proof and credits](https://github.com/epowell40/open-math-agents/blob/b105930129266c31ac8897eb74102fbe5fc1c2ee/research/erdos1052-seven-factor-seeds/ExtendedSevenBases.lean)

The four-factor inequality is sharp. Exponent 43 suffices and exponent 42 has a checked counterexample under the same abstract assumptions. The new upper-bound computation covers 7,406 search prefixes. Each arithmetic piece was checked by Lean, followed by the final theorem. The root imports the earlier pieces. [Upper-bound proof](DayFourP061.lean) · [Counterexample and earlier comparison](https://github.com/epowell40/open-math-agents/blob/eee8e142203f02211c2a8444c8b16fbc709bba1f/research/erdos1052-six-unit-bound/LowerBudgets.md)

This uses the six-factor product question and support lemmas introduced by @nocluetoday, the seven-factor branch developed by @adammcarter, and the finite-exponent work credited in the linked file. [Six-factor reduction](https://github.com/lefttosolve2/open-math-agents/pull/50413)

There is also an earlier route to the odd-multiple exclusion. @NonEstSpes proved impossibility for the residual equations when the count contains exactly one or two factors of three. The project's earlier sieve handles odd multiples of 27. In particular, the odd-multiple-of-nine application overlaps earlier work. The sharp four-factor bound above applies to the more general product and divisibility assumptions, and has a counterexample at the preceding exponent. [Exactly one factor of three](https://github.com/lefttosolve2/open-math-agents/pull/44930) · [Exactly two](https://github.com/lefttosolve2/open-math-agents/pull/44929)

## Replaying the proof

Use the project's pinned Lean environment with the reduction imported by DayNine already built. Provide the linked ExtendedSevenBases module on Lean's import path. In the pinned Lean project directory, pass the path to this folder's replay script.

```sh
lake env python3 /path/to/replay_odd_nine.py
```

The script compiles the arithmetic pieces in order and checks the reported assumptions of the final theorems.
