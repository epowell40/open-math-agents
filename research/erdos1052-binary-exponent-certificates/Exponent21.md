# A unitary perfect number cannot be halved exactly 21 times before becoming odd

The proof applies to every unitary perfect number. It rules out the possibility that its prime factorization contains exactly 21 copies of two. The size of the number and the number of repetitions of each odd prime are unrestricted. [Connection to the original problem](NightDemandRootActual.lean)

The proof explores the possible odd prime powers in increasing order. At each step, distinct primes in the denominator of the remaining fraction require distinct prime powers. This bounds the size and number of the remaining choices. Lean checks every proposed cutoff and verifies that the branches cover all the possibilities. [Denominator bound](NightDemandBounds.lean) · [Proof that a completed search entails the result](NightDemandNodeMeaning.lean)

Lean 4.33.1 checked 31,655 states and 123,525 odd candidates in 362 modules including the final combination. A second audit compared all recorded source and compiled fingerprints and re-read each module's assumption report. The final theorem OMA.BinaryDemand.no_exponent_21 was checked at 11/29/2026 20:58:01. The combined SHA-256 fingerprint is 9071a3c37a2eb4137ebe5f4ab29ba358b3649997fc0634ffd4e9e90cdcab3d29.

To reproduce, download this directory, install Python 3 and SymPy, and use the project's pinned Lean 4.33.1 environment with the imported Erdős 1052 parent reduction prepared. Run the following command in that environment. [Project verification instructions](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) · [Replay program](replay_binary_exponent.py)

    lake env python3 /absolute/path/to/replay_binary_exponent.py --exponent 21 --work /absolute/path/to/empty-directory

The project's earlier prime-power argument through exponent 13 is due to @ChristFollower873461. Wall discusses the earlier computational work of Subbarao. [Project proof through 13](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R3.H1.lean) · [Wall's paper](https://doi.org/10.4153/CMB-1975-021-9)
