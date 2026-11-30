# Five copies of 3 in Erdős problem 1052

Suppose 3 is the only odd prime that appears more than once in a unitary perfect number. Then 3 cannot appear exactly five times, however large the number may be. The proof also establishes H1 in the project's earlier split into the five-copy and seven-copy cases. [Formal conclusions](FiveComplete.lean) · [Project split](https://github.com/lefttosolve2/open-math-agents/blob/87114239b2c3612d15a2d62a0e82ecb70e725756/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean)

Count the factors of two in a possible example. For counts from 0 through 63, each exact equation forces a short sequence of prime divisors until it contradicts an earlier requirement. For counts of at least 64, every candidate must contain 61 and 31. Starting with these two primes, the proof bounds how much each further prime could contribute and checks every remaining choice. [Small counts](FiveSmall.lean) · [Why 61 and 31 are forced](FiveActualBridge.lean) · [Why the search rules are sufficient](FiveTreeMeaning.lean)

Lean 4.33.1 verified 1,665 arithmetic pieces covering 361,427 states. An independent audit reread their sources, compiled outputs and theorem logs. Both final conclusions use only the ordinary assumptions accepted by the project. The aggregate SHA-256 fingerprint was b565c6908f9ad998e00f72e6c415913b4f5c17f92736ef78589d5f744ef49294. [Steps joining the cases](FiveConclusion.lean)

## Reproduce the result

Download this research directory and use the pinned project environment. Prepare the fourteen project imports with the linked helper. Its source checks and setup through the line exporting LEAN_PATH apply here. The five-copy package includes its own supporting files. It requires Python 3.10 or later with SymPy and GNU coreutils. [Pinned setup and import builder](https://github.com/epowell40/open-math-agents/blob/f12f31d10905b8121707d817f6198c9aa163e495/research/erdos1052-seven-factor-proof/PrepareProject.md) · [Replay program](replay_five_kernel.py)

    lake env python3 /absolute/path/to/replay_five_kernel.py --work /absolute/path/to/empty-directory --jobs 2

The program recreates the hints and partition, checks both fingerprints and asks Lean to check the components in dependency order. Add `--sample` for the first four pieces. The complete replay also checks the final exclusion and the official H1 statement.

The prime-factor balance, the split by the number of factors of 3 and the earlier bounds come from Left to Solve contributors, including @nocluetoday, @aroth01, @ryansolves and @futurum-dev. The large-count argument adapts the previously published seven-copy estimates to the five-copy constants. [Earlier estimates and credits](https://github.com/epowell40/open-math-agents/blob/d15a65c031be82b818bbadb54f99bf3f3f0fbfbe/research/erdos1052-seven-factor-proof/SevenReplay.md)